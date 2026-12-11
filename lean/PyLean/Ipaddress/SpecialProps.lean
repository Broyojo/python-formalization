import PyLean.Ipaddress.Special

/-!
Properties of the special-purpose flags (`Special.lean`), CPython 3.15.2 `Lib/ipaddress.py`. Each
address flag is characterised over every address by the ranges of the registry blocks it names,
written as half-open intervals `[lo, hi)` computed by hand from the dotted or hextet text of the
table; the proofs go through `contains` (`_BaseNetwork.__contains__`, :741, the netmask test), so a
wrong prefix length, a wrong mask computation or a wrong table entry breaks them.
-/

namespace PyLean.Ipaddress

open PyLean

/-- `lo <= x < hi`. -/
def inR (lo hi x : Nat) : Bool := decide (lo ≤ x) && decide (x < hi)

theorem contains_lit (b a p x : Nat) (hv : decide (Net.Valid ⟨b, a, p, none⟩) = true)
    (hx : x < 2 ^ b) : contains ⟨b, a, p, none⟩ x = inR a (a + 2 ^ (b - p)) x := by
  rw [contains_eq_mem _ x (of_decide_eq_true hv) hx]
  rfl

theorem mapped_lt {ip v : Nat} (h : ipv4Mapped ip = some v) : v < 2 ^ 32 := by
  unfold ipv4Mapped at h
  split at h
  · cases h; exact Nat.and_lt_two_pow _ (by decide)
  · cases h

/-! ## IPv4 addresses -/

/-- `IPv4Address.is_reserved` (:1309-1318) holds exactly for `240.0.0.0` to `255.255.255.255`
(`240.0.0.0/4`, the docstring's "reserved IPv4 Network range"), for every 32-bit `_ip` (the type
invariant of `IPv4Address`; interfaces inherit the property). -/
def IsReserved4Spec : Prop := ∀ ip, ip < 2 ^ 32 → isReserved4 ip = inR 0xF0000000 0x100000000 ip

theorem isReserved4Spec_proven : IsReserved4Spec := by
  intro ip h
  simp only [isReserved4, v4Reserved, n4]
  rw [contains_lit _ _ _ _ (by decide) h]

/-- `IPv4Address.is_multicast` (:1360-1369) holds exactly for `224.0.0.0` to `239.255.255.255`
(RFC 3171, the docstring's reference). -/
def IsMulticast4Spec : Prop := ∀ ip, ip < 2 ^ 32 → isMulticast4 ip = inR 0xE0000000 0xF0000000 ip

theorem isMulticast4Spec_proven : IsMulticast4Spec := by
  intro ip h
  simp only [isMulticast4, v4Multicast, n4]
  rw [contains_lit _ _ _ _ (by decide) h]

/-- `IPv4Address.is_loopback` (:1382-1390) holds exactly for `127.0.0.0` to `127.255.255.255`
(RFC 3330). -/
def IsLoopback4Spec : Prop := ∀ ip, ip < 2 ^ 32 → isLoopback4 ip = inR 0x7F000000 0x80000000 ip

theorem isLoopback4Spec_proven : IsLoopback4Spec := by
  intro ip h
  simp only [isLoopback4, v4Loopback, n4]
  rw [contains_lit _ _ _ _ (by decide) h]

/-- `IPv4Address.is_link_local` (:1392-1400) holds exactly for `169.254.0.0` to `169.254.255.255`
(RFC 3927). -/
def IsLinkLocal4Spec : Prop := ∀ ip, ip < 2 ^ 32 → isLinkLocal4 ip = inR 0xA9FE0000 0xA9FF0000 ip

theorem isLinkLocal4Spec_proven : IsLinkLocal4Spec := by
  intro ip h
  simp only [isLinkLocal4, v4LinkLocal, n4]
  rw [contains_lit _ _ _ _ (by decide) h]

/-- `IPv4Address.is_unspecified` (:1371-1380) holds exactly for `0.0.0.0`: the comparison with
`_unspecified_address` is `_BaseAddress.__eq__` on two IPv4 addresses (:569-574). -/
def IsUnspecified4Spec : Prop := ∀ ip, isUnspecified4 ip = decide (ip = 0)

theorem isUnspecified4Spec_proven : IsUnspecified4Spec := by
  intro ip
  simp [isUnspecified4, addrEq, versionOf]

/-- The ranges of the IPv4 private blocks, :1577-1592, as `[lo, hi)`. -/
def priv4 (ip : Nat) : Bool :=
  inR 0x00000000 0x01000000 ip || inR 0x0A000000 0x0B000000 ip || inR 0x7F000000 0x80000000 ip ||
  inR 0xA9FE0000 0xA9FF0000 ip || inR 0xAC100000 0xAC200000 ip || inR 0xC0000000 0xC0000100 ip ||
  inR 0xC00000AA 0xC00000AC ip || inR 0xC0000200 0xC0000300 ip || inR 0xC0A80000 0xC0A90000 ip ||
  inR 0xC6120000 0xC6140000 ip || inR 0xC6336400 0xC6336500 ip || inR 0xCB007100 0xCB007200 ip ||
  inR 0xF0000000 0x100000000 ip || inR 0xFFFFFFFF 0x100000000 ip

/-- `IPv4Address.is_private` (:1320-1340) holds exactly for an address in one of the fourteen
not-globally-reachable blocks of the IANA registry the docstring names (`0.0.0.0/8`, `10/8`,
`127/8`, `169.254/16`, `172.16/12`, `192.0.0/24`, `192.0.0.170/31`, `192.0.2/24`, `192.168/16`,
`198.18/15`, `198.51.100/24`, `203.0.113/24`, `240/4`, `255.255.255.255`) other than `192.0.0.9` and
`192.0.0.10` (the two `/32` exceptions); in particular it is `False` for `100.64.0.0/10`, as the docstring says. -/
def IsPrivate4Spec : Prop :=
  ∀ ip, ip < 2 ^ 32 →
    isPrivate4 ip = (priv4 ip && !inR 0xC0000009 0xC000000A ip && !inR 0xC000000A 0xC000000B ip)

theorem isPrivate4Spec_proven : IsPrivate4Spec := by
  intro ip h
  simp only [isPrivate4, v4PrivateNets, v4PrivateExc, n4, List.any_cons, List.any_nil,
    List.all_cons, List.all_nil, Bool.or_false, Bool.and_true]
  simp (disch := decide) only [contains_lit (hx := h)]
  simp only [priv4, Nat.reduceSub, Nat.reducePow, Nat.reduceAdd, Bool.and_assoc, Bool.or_assoc]

/-- `IPv4Address.is_global` (:1342-1358) is the opposite of `is_private` except on
`100.64.0.0/10` (`100.64.0.0` to `100.127.255.255`), where both are `False`, as both docstrings
say. -/
def IsGlobal4Spec : Prop :=
  ∀ ip, ip < 2 ^ 32 →
    isGlobal4 ip = (!inR 0x64400000 0x64800000 ip && !isPrivate4 ip) ∧
    (inR 0x64400000 0x64800000 ip = true → isPrivate4 ip = false ∧ isGlobal4 ip = false)

theorem isGlobal4Spec_proven : IsGlobal4Spec := by
  intro ip h
  have hg : isGlobal4 ip = (!inR 0x64400000 0x64800000 ip && !isPrivate4 ip) := by
    simp only [isGlobal4, v4Public, n4]
    rw [contains_lit _ _ _ _ (by decide) h]
  refine ⟨hg, fun hp => ?_⟩
  have hpriv : isPrivate4 ip = false := by
    rw [isPrivate4Spec_proven ip h]
    simp only [inR, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [priv4, inR, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
      Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  refine ⟨hpriv, ?_⟩
  rw [hg, hp]; rfl

/-! ## IPv6 addresses -/

/-- The IPv6 private blocks, :2382-2396, and the exceptions, :2398-2405, as `[lo, hi)`. -/
def priv6 (ip : Nat) : Bool :=
  (inR (hx8 0 0 0 0 0 0 0 1) (hx8 0 0 0 0 0 0 0 2) ip || inR 0 1 ip ||
   inR (hx8 0 0 0 0 0 0xffff 0 0) (hx8 0 0 0 0 1 0 0 0) ip ||
   inR (hx8 0x64 0xff9b 1 0 0 0 0 0) (hx8 0x64 0xff9b 2 0 0 0 0 0) ip ||
   inR (hx8 0x100 0 0 0 0 0 0 0) (hx8 0x100 0 0 1 0 0 0 0) ip ||
   inR (hx8 0x2001 0 0 0 0 0 0 0) (hx8 0x2001 0x200 0 0 0 0 0 0) ip ||
   inR (hx8 0x2001 0xdb8 0 0 0 0 0 0) (hx8 0x2001 0xdb9 0 0 0 0 0 0) ip ||
   inR (hx8 0x2002 0 0 0 0 0 0 0) (hx8 0x2003 0 0 0 0 0 0 0) ip ||
   inR (hx8 0x3fff 0 0 0 0 0 0 0) (hx8 0x3fff 0x1000 0 0 0 0 0 0) ip ||
   inR (hx8 0xfc00 0 0 0 0 0 0 0) (hx8 0xfe00 0 0 0 0 0 0 0) ip ||
   inR (hx8 0xfe80 0 0 0 0 0 0 0) (hx8 0xfec0 0 0 0 0 0 0 0) ip) &&
  !(inR (hx8 0x2001 1 0 0 0 0 0 1) (hx8 0x2001 1 0 0 0 0 0 3) ip ||
    inR (hx8 0x2001 3 0 0 0 0 0 0) (hx8 0x2001 4 0 0 0 0 0 0) ip ||
    inR (hx8 0x2001 4 0x112 0 0 0 0 0) (hx8 0x2001 4 0x113 0 0 0 0 0) ip ||
    inR (hx8 0x2001 0x20 0 0 0 0 0 0) (hx8 0x2001 0x40 0 0 0 0 0 0) ip)

end PyLean.Ipaddress
