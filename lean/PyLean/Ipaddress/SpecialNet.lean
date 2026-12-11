import PyLean.Ipaddress.SpecialProps

/-!
IPv6 address flags and network flags: properties of `Special.lean`, CPython 3.15.2
`Lib/ipaddress.py`. See `SpecialProps.lean` for the IPv4 address flags.
-/

namespace PyLean.Ipaddress

open PyLean

theorem inR_iff (lo hi x : Nat) : inR lo hi x = true ↔ lo ≤ x ∧ x < hi := by simp [inR]

theorem inR_eq_false (lo hi x : Nat) : inR lo hi x = false ↔ ¬(lo ≤ x ∧ x < hi) := by
  rw [← inR_iff]; simp

/-- The IPv4 `is_private` ranges, as `IsPrivate4Spec` states them. -/
def priv4x (v : Nat) : Bool := priv4 v && !inR 0xC0000009 0xC000000A v && !inR 0xC000000A 0xC000000B v

/-- An IPv6 flag that looks through `ipv4_mapped`: the IPv4 formula of the embedded address, or the
IPv6 formula. -/
def viaMapped (f4 f6 : Nat → Bool) (ip : Nat) : Bool :=
  match ipv4Mapped ip with
  | some v => f4 v
  | none => f6 ip

theorem viaMapped_congr {g4 g6 : Nat → Bool} {f4 f6 : Nat → Bool} (ip : Nat)
    (h4 : ∀ v, v < 2 ^ 32 → g4 v = f4 v) (h6 : ipv4Mapped ip = none → g6 ip = f6 ip) :
    (match ipv4Mapped ip with | some v => g4 v | none => g6 ip) = viaMapped f4 f6 ip := by
  unfold viaMapped
  cases hm : ipv4Mapped ip with
  | none => exact h6 hm
  | some v => exact h4 v (mapped_lt hm)

/-- `IPv6Address.is_multicast` (:2037-2049): for an IPv4-mapped address, the embedded address in
`224.0.0.0/4`; otherwise `ff00::/8`, for every 128-bit `_ip`. -/
def IsMulticast6Spec : Prop := ∀ ip, ip < 2 ^ 128 →
  isMulticast6 ip = viaMapped (inR 0xE0000000 0xF0000000) (inR (hx8 0xff00 0 0 0 0 0 0 0) (2 ^ 128)) ip

theorem isMulticast6Spec_proven : IsMulticast6Spec := by
  intro ip h
  apply viaMapped_congr ip (fun v hv => isMulticast4Spec_proven v hv)
  intro _
  simp only [v6Multicast, n6]
  rw [contains_lit _ _ _ _ (by decide) h]
  simp only [hx8]

/-- `IPv6Address.is_reserved` (:2051-2063): for an IPv4-mapped address, the embedded address in
`240.0.0.0/4`; otherwise the fifteen `_reserved_networks` (RFC 4291 2.4 "Reserved by IETF"), which
together are `0000::`-`1fff:...`, `4000::`-`fbff:...` and `fe00::`-`fe7f:...`. -/
def IsReserved6Spec : Prop := ∀ ip, ip < 2 ^ 128 →
  isReserved6 ip = viaMapped (inR 0xF0000000 0x100000000)
    (fun ip => inR 0 (hx8 0x2000 0 0 0 0 0 0 0) ip || inR (hx8 0x4000 0 0 0 0 0 0 0) (hx8 0xfc00 0 0 0 0 0 0 0) ip ||
      inR (hx8 0xfe00 0 0 0 0 0 0 0) (hx8 0xfe80 0 0 0 0 0 0 0) ip) ip

theorem isReserved6Spec_proven : IsReserved6Spec := by
  intro ip h
  apply viaMapped_congr ip (fun v hv => isReserved4Spec_proven v hv)
  intro _
  simp only [v6ReservedNets, n6, List.any_cons, List.any_nil, Bool.or_false]
  simp (disch := decide) only [contains_lit (hx := h)]
  simp only [hx8, Nat.reduceSub, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, inR_iff]
  omega

/-- `IPv6Address.is_link_local` (:2065-2076): for an IPv4-mapped address, the embedded address in
`169.254.0.0/16`; otherwise `fe80::/10` (RFC 4291). -/
def IsLinkLocal6Spec : Prop := ∀ ip, ip < 2 ^ 128 →
  isLinkLocal6 ip = viaMapped (inR 0xA9FE0000 0xA9FF0000)
    (inR (hx8 0xfe80 0 0 0 0 0 0 0) (hx8 0xfec0 0 0 0 0 0 0 0)) ip

theorem isLinkLocal6Spec_proven : IsLinkLocal6Spec := by
  intro ip h
  apply viaMapped_congr ip (fun v hv => isLinkLocal4Spec_proven v hv)
  intro _
  simp only [v6LinkLocal, n6]
  rw [contains_lit _ _ _ _ (by decide) h]
  simp only [hx8]

/-- `IPv6Address.is_site_local` (:2078-2090) holds exactly for `fec0::/10` (RFC 3513 2.5.6), with
no `ipv4_mapped` step: an IPv4-mapped address is never site-local. -/
def IsSiteLocal6Spec : Prop := ∀ ip, ip < 2 ^ 128 →
  isSiteLocal6 ip = inR (hx8 0xfec0 0 0 0 0 0 0 0) (hx8 0xff00 0 0 0 0 0 0 0) ip

theorem isSiteLocal6Spec_proven : IsSiteLocal6Spec := by
  intro ip h
  simp only [isSiteLocal6, v6SiteLocal, n6]
  rw [contains_lit _ _ _ _ (by decide) h]
  simp only [hx8]

/-- `IPv6Address.is_unspecified` (:2137-2149): `::`, or an IPv4-mapped address whose embedded
address is `0.0.0.0` (that is, `::ffff:0.0.0.0`). -/
def IsUnspecified6Spec : Prop := ∀ ip,
  isUnspecified6 ip = viaMapped (fun v => decide (v = 0)) (fun ip => ip == 0) ip

theorem isUnspecified6Spec_proven : IsUnspecified6Spec := by
  intro ip
  unfold isUnspecified6 viaMapped
  cases ipv4Mapped ip with
  | none => rfl
  | some v => exact isUnspecified4Spec_proven v

/-- `IPv6Address.is_loopback` (:2151-2163): `::1`, or an IPv4-mapped address whose embedded address
is in `127.0.0.0/8`. -/
def IsLoopback6Spec : Prop := ∀ ip,
  isLoopback6 ip = viaMapped (inR 0x7F000000 0x80000000) (fun ip => ip == 1) ip

theorem isLoopback6Spec_proven : IsLoopback6Spec := by
  intro ip
  unfold isLoopback6 viaMapped
  cases hm : ipv4Mapped ip with
  | none => rfl
  | some v => exact isLoopback4Spec_proven v (mapped_lt hm)

/-- `IPv6Address.is_private` (:2092-2115): for an IPv4-mapped address, the IPv4 rule
(`IsPrivate4Spec`; "address.is_private == address.ipv4_mapped.is_private" in the docstring);
otherwise one of the eleven not-globally-reachable blocks of the IANA IPv6 registry and none of
the exceptions (`priv6`, where adjacent exceptions are merged). -/
def IsPrivate6Spec : Prop := ∀ ip, ip < 2 ^ 128 → isPrivate6 ip = viaMapped priv4x priv6 ip

theorem isPrivate6Spec_proven : IsPrivate6Spec := by
  intro ip h
  apply viaMapped_congr ip (fun v hv => isPrivate4Spec_proven v hv)
  intro _
  simp only [v6PrivateNets, v6PrivateExc, n6, List.any_cons, List.any_nil, List.all_cons,
    List.all_nil, Bool.or_false, Bool.and_true]
  simp (disch := decide) only [contains_lit (hx := h)]
  simp only [priv6, hx8, Nat.reduceSub, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, inR_iff,
    inR_eq_false]
  omega

/-- `IPv6Address.is_global` (:2117-2135): for an IPv4-mapped address, the IPv4 rule
(`IsGlobal4Spec`: outside `100.64.0.0/10` and not private; "address.is_global ==
address.ipv4_mapped.is_global"); otherwise exactly the opposite of `is_private`. -/
def IsGlobal6Spec : Prop := ∀ ip, ip < 2 ^ 128 →
  isGlobal6 ip = viaMapped (fun v => !inR 0x64400000 0x64800000 v && !priv4x v) (fun ip => !priv6 ip) ip

theorem isGlobal6Spec_proven : IsGlobal6Spec := by
  intro ip h
  have hp := isPrivate6Spec_proven ip h
  unfold isGlobal6 viaMapped
  cases hm : ipv4Mapped ip with
  | none =>
    dsimp only
    rw [hp]
    simp only [viaMapped, hm]
  | some v =>
    have hv := mapped_lt hm
    dsimp only
    rw [(isGlobal4Spec_proven v hv).1, isPrivate4Spec_proven v hv]
    rfl

/-! ## Networks -/

theorem convex_net (n : Net) (hv : n.Valid) (lo hi : Nat) (f : Nat → Bool)
    (hf : ∀ x, x < 2 ^ n.bits → f x = inR lo hi x) :
    (f n.addr && f (n.addr + (n.size - 1))) = true ↔ ∀ x, n.mem x = true → f x = true := by
  have hle := Net.addr_add_size_le n hv
  have hpos := Net.size_pos n
  rw [hf _ (by omega), hf _ (by omega)]
  simp only [Net.mem, inR, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨⟨h1, _⟩, _, h4⟩ x ⟨hx1, hx2⟩
    rw [hf x (by omega)]
    simp only [inR, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · intro hall
    have a1 := hall n.addr ⟨Nat.le_refl _, by omega⟩
    have a2 := hall (n.addr + (n.size - 1)) ⟨by omega, by omega⟩
    rw [hf _ (by omega)] at a1 a2
    simp only [inR, Bool.and_eq_true, decide_eq_true_eq] at a1 a2
    omega

/-- `_BaseNetwork.is_multicast` (:1015-1025). The documented rule (Doc/library/ipaddress.rst,
IPv4Network attributes: "true for the network as a whole if they are true for both the network
address and the broadcast address"), with the broadcast address the block's last address
`network + size - 1`, for every valid network of either version; and for an IPv4 network, true
exactly when every address of the block is multicast. -/
def NetMulticastSpec : Prop :=
  (∀ n : Net, n.Valid → IsVersion n.bits →
    netIsMulticast n = (byFamily isMulticast4 isMulticast6 n.bits n.addr &&
      byFamily isMulticast4 isMulticast6 n.bits (n.addr + (n.size - 1)))) ∧
  (∀ n : Net, n.Valid → n.bits = 32 → (netIsMulticast n = true ↔ ∀ x, n.mem x = true → isMulticast4 x = true))

theorem netMulticastSpec_proven : NetMulticastSpec := by
  refine ⟨fun n hv _ => by rw [netIsMulticast, Net.broadcast_eq n hv], fun n hv hb => ?_⟩
  rw [netIsMulticast, Net.broadcast_eq n hv]
  simp only [byFamily, hb]
  exact convex_net n hv _ _ _ (fun x hx => isMulticast4Spec_proven x (hb ▸ hx))

/-- `_BaseNetwork.is_reserved` (:1047-1057): the documented endpoint rule for both versions; for an
IPv4 network, true exactly when every address is in `240.0.0.0/4`. (For IPv6 the endpoint rule is
all that holds: `::/8` is reserved though it holds `::ffff:1.2.3.4`, which is not, because the
address flag looks through `ipv4_mapped`; the documentation promises only the endpoint rule.) -/
def NetReservedSpec : Prop :=
  (∀ n : Net, n.Valid → IsVersion n.bits →
    netIsReserved n = (byFamily isReserved4 isReserved6 n.bits n.addr &&
      byFamily isReserved4 isReserved6 n.bits (n.addr + (n.size - 1)))) ∧
  (∀ n : Net, n.Valid → n.bits = 32 → (netIsReserved n = true ↔ ∀ x, n.mem x = true → isReserved4 x = true))

theorem netReservedSpec_proven : NetReservedSpec := by
  refine ⟨fun n hv _ => by rw [netIsReserved, Net.broadcast_eq n hv], fun n hv hb => ?_⟩
  rw [netIsReserved, Net.broadcast_eq n hv]
  simp only [byFamily, hb]
  exact convex_net n hv _ _ _ (fun x hx => isReserved4Spec_proven x (hb ▸ hx))

/-- `_BaseNetwork.is_link_local` (:1059-1068): the documented endpoint rule; for an IPv4 network,
true exactly when every address is in `169.254.0.0/16`. -/
def NetLinkLocalSpec : Prop :=
  (∀ n : Net, n.Valid → IsVersion n.bits →
    netIsLinkLocal n = (byFamily isLinkLocal4 isLinkLocal6 n.bits n.addr &&
      byFamily isLinkLocal4 isLinkLocal6 n.bits (n.addr + (n.size - 1)))) ∧
  (∀ n : Net, n.Valid → n.bits = 32 → (netIsLinkLocal n = true ↔ ∀ x, n.mem x = true → isLinkLocal4 x = true))

theorem netLinkLocalSpec_proven : NetLinkLocalSpec := by
  refine ⟨fun n hv _ => by rw [netIsLinkLocal, Net.broadcast_eq n hv], fun n hv hb => ?_⟩
  rw [netIsLinkLocal, Net.broadcast_eq n hv]
  simp only [byFamily, hb]
  exact convex_net n hv _ _ _ (fun x hx => isLinkLocal4Spec_proven x (hb ▸ hx))

/-- `_BaseNetwork.is_loopback` (:1110-1120): the documented endpoint rule; for an IPv4 network,
true exactly when every address is in `127.0.0.0/8`. -/
def NetLoopbackSpec : Prop :=
  (∀ n : Net, n.Valid → IsVersion n.bits →
    netIsLoopback n = (byFamily isLoopback4 isLoopback6 n.bits n.addr &&
      byFamily isLoopback4 isLoopback6 n.bits (n.addr + (n.size - 1)))) ∧
  (∀ n : Net, n.Valid → n.bits = 32 → (netIsLoopback n = true ↔ ∀ x, n.mem x = true → isLoopback4 x = true))

theorem netLoopbackSpec_proven : NetLoopbackSpec := by
  refine ⟨fun n hv _ => by rw [netIsLoopback, Net.broadcast_eq n hv], fun n hv hb => ?_⟩
  rw [netIsLoopback, Net.broadcast_eq n hv]
  simp only [byFamily, hb]
  exact convex_net n hv _ _ _ (fun x hx => isLoopback4Spec_proven x (hb ▸ hx))

/-- `IPv6Network.is_site_local` (:2358-2371): the documented endpoint rule
(Doc/library/ipaddress.rst, IPv6Network.is_site_local), and true exactly when every address of the
block is in `fec0::/10`. -/
def NetSiteLocalSpec : Prop :=
  ∀ n : Net, n.Valid → n.bits = 128 →
    netIsSiteLocal6 n = (isSiteLocal6 n.addr && isSiteLocal6 (n.addr + (n.size - 1))) ∧
    (netIsSiteLocal6 n = true ↔ ∀ x, n.mem x = true → isSiteLocal6 x = true)

theorem netSiteLocalSpec_proven : NetSiteLocalSpec := by
  intro n hv hb
  have e : netIsSiteLocal6 n = (isSiteLocal6 n.addr && isSiteLocal6 (n.addr + (n.size - 1))) := by
    rw [netIsSiteLocal6, Net.broadcast_eq n hv]
  refine ⟨e, ?_⟩
  rw [e]
  exact convex_net n hv _ _ _ (fun x hx => isSiteLocal6Spec_proven x (hb ▸ hx))

/-- `_BaseNetwork.is_unspecified` (:1099-1108, `netIsUnspecified` in `Exploded`): the documented
endpoint rule for both versions, and an IPv4 network is unspecified exactly when every address of
it is `0.0.0.0` (that is, it is `0.0.0.0/32`). -/
def NetUnspecifiedSpec : Prop :=
  (∀ n : Net, n.Valid → IsVersion n.bits →
    netIsUnspecified n = (addrIsUnspecified n.bits n.addr && addrIsUnspecified n.bits (n.addr + (n.size - 1)))) ∧
  (∀ n : Net, n.Valid → n.bits = 32 → (netIsUnspecified n = true ↔ ∀ x, n.mem x = true → x = 0))

theorem netUnspecifiedSpec_proven : NetUnspecifiedSpec := by
  refine ⟨fun n hv _ => by rw [netIsUnspecified, Net.broadcast_eq n hv], fun n hv hb => ?_⟩
  rw [netIsUnspecified, Net.broadcast_eq n hv]
  have hf : ∀ x, x < 2 ^ n.bits → addrIsUnspecified n.bits x = inR 0 1 x := by
    intro x _
    simp only [addrIsUnspecified, hb, inR]
    cases x <;> simp
  rw [convex_net n hv 0 1 _ hf]
  constructor
  · intro h x hx
    have := h x hx
    simp only [addrIsUnspecified, hb] at this
    simpa using this
  · intro h x hx
    simp only [addrIsUnspecified, hb]
    simp [h x hx]

/-- `_BaseNetwork.is_private` (:1070-1085): true exactly when one block of the family's
`_private_networks` holds the whole network (both ends) and no block of
`_private_networks_exceptions` holds either end, for every valid network of either version. -/
def NetPrivateSpec : Prop :=
  ∀ n : Net, n.Valid → IsVersion n.bits →
    netIsPrivate n = ((privTables n.bits).1.any (fun p => p.mem n.addr && p.mem (n.addr + (n.size - 1))) &&
      (privTables n.bits).2.all (fun e => !e.mem n.addr && !e.mem (n.addr + (n.size - 1))))

theorem privTables_valid : ∀ b, IsVersion b →
    (∀ p ∈ (privTables b).1, p.Valid ∧ p.bits = b) ∧ (∀ p ∈ (privTables b).2, p.Valid ∧ p.bits = b) := by
  intro b hb
  rcases hb with hb | hb <;> subst hb <;> decide

theorem any_congr_mem {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem all_congr_mem {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem netPrivateSpec_proven : NetPrivateSpec := by
  intro n hv hb
  have hle := Net.addr_add_size_le n hv
  have hpos := Net.size_pos n
  obtain ⟨h1, h2⟩ := privTables_valid n.bits hb
  rw [netIsPrivate, Net.broadcast_eq n hv]
  congr 1
  · apply any_congr_mem
    intro p hp
    obtain ⟨pv, pb⟩ := h1 p hp
    rw [contains_eq_mem p _ pv (by rw [pb]; omega), contains_eq_mem p _ pv (by rw [pb]; omega)]
  · apply all_congr_mem
    intro p hp
    obtain ⟨pv, pb⟩ := h2 p hp
    rw [contains_eq_mem p _ pv (by rw [pb]; omega), contains_eq_mem p _ pv (by rw [pb]; omega)]

/-- The documented rule for `is_private` of a network (Doc/library/ipaddress.rst, IPv4Network
attributes, which IPv6Network refers to): "true for the network as a whole if they are true for
both the network address and the broadcast address". Refuted: `_BaseNetwork.is_private` reads the
tables directly and never looks through `ipv4_mapped`, so `IPv6Network('::ffff:8.8.8.8/128')` is
private (`::ffff:0:0/96` is in the IPv6 table) while its only address, `::ffff:8.8.8.8`, is not
(and is global). `IPv4Network('0.0.0.0/0')` is another counterexample: both ends are private, in
different blocks. -/
def NetPrivateDocRule : Prop :=
  ∀ n : Net, n.Valid → IsVersion n.bits →
    netIsPrivate n = (byFamily isPrivate4 isPrivate6 n.bits n.addr && byFamily isPrivate4 isPrivate6 n.bits n.broadcast)

theorem netPrivateDocRule_refuted : ¬NetPrivateDocRule := by
  intro h
  have := h (n6 (hx8 0 0 0 0 0 0xffff 0x0808 0x0808) 128) (by decide) (Or.inr rfl)
  revert this; decide

/-- `is_private` and `is_global` of a one-address network and of its address: for an IPv4 `/32`
network both agree with `IPv4Address` (`IPv4Network.is_global`, :1551-1563, and
`_BaseNetwork.is_private`); for an IPv6 `/128` network whose address is not IPv4-mapped both agree
with `IPv6Address` (`_BaseNetwork.is_global`, :1087-1096, is `not is_private`). The IPv4-mapped
case is `NetPrivateDocRule`, refuted. -/
def NetHostAgrees : Prop :=
  (∀ a, a < 2 ^ 32 → netIsPrivate (n4 a 32) = isPrivate4 a ∧ netIsGlobal4 (n4 a 32) = isGlobal4 a) ∧
  (∀ a, a < 2 ^ 128 → ipv4Mapped a = none →
    netIsPrivate (n6 a 128) = isPrivate6 a ∧ netIsGlobal (n6 a 128) = isGlobal6 a)

theorem broadcast_host (b a : Nat) : (⟨b, a, b, none⟩ : Net).broadcast = a := by
  have h0 : allOnes b >>> b = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (by unfold allOnes; have := Nat.two_pow_pos b; omega)
  simp [Net.broadcast, Net.hostmask, Net.netmask, ipIntFromPrefix, h0]

theorem netHostAgrees_proven : NetHostAgrees := by
  constructor
  · intro a _
    have hb : (n4 a 32).broadcast = a := broadcast_host 32 a
    have hp : netIsPrivate (n4 a 32) = isPrivate4 a := by
      simp only [netIsPrivate, hb, privTables, isPrivate4]
      simp [n4]
    refine ⟨hp, ?_⟩
    simp only [netIsGlobal4, hp, hb, isGlobal4]
    simp [n4]
  · intro a _ hm
    have hb : (n6 a 128).broadcast = a := broadcast_host 128 a
    have hp : netIsPrivate (n6 a 128) = isPrivate6 a := by
      simp only [netIsPrivate, hb, privTables, isPrivate6, hm]
      simp [n6]
    refine ⟨hp, ?_⟩
    simp only [netIsGlobal, hp, isGlobal6, hm]

/-- `IPv4Network.is_global` (:1551-1563): for every valid IPv4 network, `is_global` is "not both
ends in `100.64.0.0/10` (`100.64.0.0` to `100.127.255.255`) and not `is_private`", so `is_private`
and `is_global` are never both true. -/
def NetGlobal4Spec : Prop :=
  ∀ n : Net, n.Valid → n.bits = 32 →
    netIsGlobal4 n = (!(inR 0x64400000 0x64800000 n.addr && inR 0x64400000 0x64800000 (n.addr + (n.size - 1)))
      && !netIsPrivate n) ∧
    ¬(netIsPrivate n = true ∧ netIsGlobal4 n = true)

theorem netGlobal4Spec_proven : NetGlobal4Spec := by
  intro n hv hb
  have hle := Net.addr_add_size_le n hv
  have hpos := Net.size_pos n
  have e : netIsGlobal4 n = (!(inR 0x64400000 0x64800000 n.addr &&
      inR 0x64400000 0x64800000 (n.addr + (n.size - 1))) && !netIsPrivate n) := by
    rw [netIsGlobal4, Net.broadcast_eq n hv]
    simp only [v4Public, n4]
    rw [contains_lit _ _ _ _ (by decide) (by rw [← hb]; omega),
      contains_lit _ _ _ _ (by decide) (by rw [← hb]; omega)]
  refine ⟨e, ?_⟩
  rw [e]
  intro ⟨h1, h2⟩
  rw [h1] at h2
  simp at h2

end PyLean.Ipaddress
