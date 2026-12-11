import PyLean.Ipaddress.Text
import PyLean.Ipaddress.SpecialNet

/-!
`IPv4Interface.ip` (:1460-1462), `IPv6Interface.ip` (:2254-2256) and `IPv6Interface.is_loopback`
(:2277-2279), CPython 3.15.2 `Lib/ipaddress.py`.
-/

namespace PyLean.Ipaddress

open PyLean

/-- `self.ip`: `IPv4Address(self._ip)` (:1460-1462) or `IPv6Address(self._ip)` (:2254-2256), the
int constructor (`_check_int_address`, then `_ip`; no scope id). -/
def ifaceIp (bits ip : Nat) : Py (Nat × Option (List Char)) := addrInit bits (.int ip)

/-- `ip` of an interface (docs: "The address (IPv4Address) without network information"), for every
interface of either version, whatever its prefix length and scope id: the address with the same
`_ip` and no scope id, so for a scoped IPv6 interface `iface.ip` prints without `%scope`
(python/cpython#129538, open), and its `str()` is `str()` of that `_ip` alone. -/
def IfaceIpSpec : Prop :=
  ∀ bits ip, IsVersion bits → ip < 2 ^ bits →
    ifaceIp bits ip = .ok (ip, none) ∧ addrStrPy bits ip none = .ok (addrText bits ip none)

theorem ifaceIpSpec_proven : IfaceIpSpec := by
  intro bits ip hb hip
  refine ⟨?_, addrStrPy_text bits ip none hb hip⟩
  have h0 : ¬ ((ip : Int) < 0) := by omega
  have h1 : ¬ ((ip : Int) > ((allOnes bits : Nat) : Int)) := by
    simp only [allOnes]
    have := Nat.one_le_two_pow (n := bits)
    omega
  rcases hb with rfl | rfl
  · simp [ifaceIp, addrInit, ipv4Init, checkIntAddress, h0, h1, Except.map]
  · simp [ifaceIp, addrInit, ipv6Init, checkIntAddress, h0, h1, bind, Except.bind, pure, Except.pure]

/-- `IPv6Interface.is_loopback`, :2277-2279: `super().is_loopback` (`IPv6Address.is_loopback`,
:2151-2163) `and self.network.is_loopback` (`_BaseNetwork.is_loopback`, :1110-1120), the network
being the masked one `__init__` builds (`ifaceNet`, without scope id). -/
def ifaceIsLoopback6 (ip p : Nat) : Bool :=
  isLoopback6 ip && netIsLoopback ⟨128, ip &&& ipIntFromPrefix 128 p, p, none⟩

theorem isLoopback6_arith (x : Nat) : isLoopback6 x =
    (if x / 2 ^ 32 = 0xFFFF then decide (0x7F000000 ≤ x % 2 ^ 32) && decide (x % 2 ^ 32 < 0x80000000)
     else x == 1) := by
  rw [isLoopback6Spec_proven x]
  unfold viaMapped
  rw [ipv4Mapped_eq]
  by_cases h : x / 2 ^ 32 = 0xFFFF <;> simp [h, inR]

/-- The same rule without the branch: `::1` or `::ffff:127.0.0.0/104`. -/
theorem isLoopback6_lin (x : Nat) : isLoopback6 x = decide (x / 16777216 = 16777087 ∨ x = 1) := by
  rw [isLoopback6_arith]
  by_cases h : x / 4294967296 = 65535
  · simp only [show (2 : Nat) ^ 32 = 4294967296 by decide, h, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  · simp only [show (2 : Nat) ^ 32 = 4294967296 by decide, h, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]; omega

/-- `IPv6Interface.is_loopback` (:2277-2279; docs: "True if the address is a loopback address" for
the address and the network rule for networks), for every 128-bit address and prefix length: true
exactly for `::1/128` and for an address in `::ffff:127.0.0.0/104` whose prefix length is at least
104 (its whole network then lies in `::ffff:127.0.0.0/104`). So `IPv6Interface('::1/64')` is not a
loopback interface, while `IPv4Interface('127.0.0.1/1')` is (`IPv4Interface` has no override:
python/cpython#151785, open). -/
def IfaceLoopback6 : Prop :=
  ∀ ip p, ip < 2 ^ 128 → p ≤ 128 →
    ifaceIsLoopback6 ip p = ((ip == 1 && p == 128) || (ip / 2 ^ 24 == 0xFFFF7F && decide (104 ≤ p)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem ifaceLoopback6_proven : IfaceLoopback6 := by
  intro ip p hip hp
  have hv := (netInit_valid 128 ip p hip hp).1
  have hb := Net.broadcast_eq _ hv
  have ha := SubnetsAux.and_ipIntFromPrefix hip hp
  have hs : (⟨128, ip &&& ipIntFromPrefix 128 p, p, none⟩ : Net).size = 2 ^ (128 - p) := rfl
  have hadd : (⟨128, ip &&& ipIntFromPrefix 128 p, p, none⟩ : Net).addr =
      ip / 2 ^ (128 - p) * 2 ^ (128 - p) := ha
  simp only [ifaceIsLoopback6, netIsLoopback, byFamily, ↓reduceIte, hb, hs, isLoopback6_lin]
  simp only [hadd, ha]
  clear hb hv hs ha hadd
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 ∨ p = 29 ∨ p = 30 ∨ p = 31 ∨ p = 32 ∨ p = 33 ∨ p = 34 ∨ p = 35 ∨ p = 36 ∨ p = 37 ∨ p = 38 ∨ p = 39 ∨ p = 40 ∨ p = 41 ∨ p = 42 ∨ p = 43 ∨ p = 44 ∨ p = 45 ∨ p = 46 ∨ p = 47 ∨ p = 48 ∨ p = 49 ∨ p = 50 ∨ p = 51 ∨ p = 52 ∨ p = 53 ∨ p = 54 ∨ p = 55 ∨ p = 56 ∨ p = 57 ∨ p = 58 ∨ p = 59 ∨ p = 60 ∨ p = 61 ∨ p = 62 ∨ p = 63 ∨ p = 64 ∨ p = 65 ∨ p = 66 ∨ p = 67 ∨ p = 68 ∨ p = 69 ∨ p = 70 ∨ p = 71 ∨ p = 72 ∨ p = 73 ∨ p = 74 ∨ p = 75 ∨ p = 76 ∨ p = 77 ∨ p = 78 ∨ p = 79 ∨ p = 80 ∨ p = 81 ∨ p = 82 ∨ p = 83 ∨ p = 84 ∨ p = 85 ∨ p = 86 ∨ p = 87 ∨ p = 88 ∨ p = 89 ∨ p = 90 ∨ p = 91 ∨ p = 92 ∨ p = 93 ∨ p = 94 ∨ p = 95 ∨ p = 96 ∨ p = 97 ∨ p = 98 ∨ p = 99 ∨ p = 100 ∨ p = 101 ∨ p = 102 ∨ p = 103 ∨ p = 104 ∨ p = 105 ∨ p = 106 ∨ p = 107 ∨ p = 108 ∨ p = 109 ∨ p = 110 ∨ p = 111 ∨ p = 112 ∨ p = 113 ∨ p = 114 ∨ p = 115 ∨ p = 116 ∨ p = 117 ∨ p = 118 ∨ p = 119 ∨ p = 120 ∨ p = 121 ∨ p = 122 ∨ p = 123 ∨ p = 124 ∨ p = 125 ∨ p = 126 ∨ p = 127 ∨ p = 128 by omega) with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;>
    simp only [Nat.reduceSub, Nat.reducePow] <;>
    (apply Bool.eq_iff_iff.mpr
     simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.reduceLeDiff, and_true,
       and_false, or_false, true_and, Nat.div_one, Nat.mul_one, Nat.add_zero]
     constructor <;> intro h <;> omega)

end PyLean.Ipaddress
