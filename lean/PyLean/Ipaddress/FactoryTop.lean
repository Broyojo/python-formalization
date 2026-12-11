import PyLean.Ipaddress.FactorySpec

/-!
The factories `ip_address` (:25-51), `ip_network` (:54-80) and `ip_interface` (:83-114), CPython
3.15.2 `Lib/ipaddress.py`.
-/

namespace PyLean.Ipaddress

open PyLean

/-! ## Which exceptions the factories catch -/

theorem ipv4Init_str_catch (s : List Char) (e : PyExc) (h : ipv4Init (.str s) = .error e) :
    factoryCatches e = true := by
  simp only [ipv4Init] at h
  split at h
  · cases h; rfl
  · rcases ipIntFromString4_class s with ⟨n, hn⟩ | ⟨m, hm⟩
    · rw [hn] at h; cases h
    · rw [hm] at h; cases h; rfl

theorem ipv6Init_str_catch (s : List Char) (e : PyExc) (h : ipv6Init (.str s) = .error e) :
    factoryCatches e = true := by
  simp only [ipv6Init, ipv6InitStr] at h
  by_cases hs : '/' ∈ s
  · simp [hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    subst h; rfl
  · cases h2 : splitScopeId s with
    | error e2 =>
      simp [hs, h2, bind, Except.bind] at h
      subst h
      revert h2
      unfold splitScopeId
      split <;> (try split) <;> (try split) <;> intro h2 <;> first | (cases h2; rfl) | cases h2
    | ok r =>
      obtain ⟨a, sc⟩ := r
      cases h3 : ipIntFromString6 a with
      | error e3 =>
        simp [hs, h2, h3, bind, Except.bind] at h
        subst h
        rcases ipIntFromString6_class a with ⟨n, hn⟩ | ⟨m, hm⟩
        · rw [hn] at h3; cases h3
        · rw [hm] at h3; cases h3; rfl
      | ok n => simp [hs, h2, h3, bind, Except.bind, pure, Except.pure] at h

theorem addrInit_str_catch (bits : Nat) (s : List Char) (e : PyExc) (h : addrInit bits (.str s) = .error e) :
    factoryCatches e = true := by
  simp only [addrInit] at h
  split at h
  · cases hc : ipv4Init (.str s) with
    | error e' => rw [hc] at h; cases h; exact ipv4Init_str_catch s _ hc
    | ok _ => rw [hc] at h; cases h
  · exact ipv6Init_str_catch s e h

theorem toBytesPy_ok (n : Nat) (h : n < 2 ^ 32) : toBytesPy 4 n = .ok (toBytesBE 4 n) := by
  unfold toBytesPy; rw [if_neg (by omega)]

theorem prefixFromIpInt32_err (n : Nat) (h : n < 2 ^ 32) (e : PyExc) (he : prefixFromIpInt 32 n = .error e) :
    ∃ m, e = .valueError m := by
  unfold prefixFromIpInt at he
  dsimp only at he
  split at he
  · rw [toBytesPy_ok n h] at he; cases he; exact ⟨_, rfl⟩
  · cases he

theorem prefixFromPrefixString_err (mp : Nat) (s : List Char) (e : PyExc)
    (h : prefixFromPrefixString mp s = .error e) : ∃ m, e = .named "NetmaskValueError" m := by
  revert h
  unfold prefixFromPrefixString reportInvalidNetmask
  split <;> (try split) <;> (try dsimp only) <;> (try split) <;> intro h <;>
    first | (cases h; exact ⟨_, rfl⟩) | cases h

theorem prefixFromIpString_catch (s : List Char) (e : PyExc) (h : prefixFromIpString s = .error e) :
    factoryCatches e = true := by
  rcases ipIntFromString4_class s with ⟨n, hn⟩ | ⟨m, hm⟩
  · have hlt := ipIntFromString4_lt s n hn
    have hx : n ^^^ allOnes 32 < 2 ^ 32 := Nat.xor_lt_two_pow hlt (by unfold allOnes; omega)
    simp only [prefixFromIpString, hn] at h
    cases h1 : prefixFromIpInt 32 n with
    | ok p => simp [h1] at h
    | error e1 =>
      obtain ⟨m1, rfl⟩ := prefixFromIpInt32_err n hlt _ h1
      simp only [h1] at h
      cases h2 : prefixFromIpInt 32 (n ^^^ allOnes 32) with
      | ok p => simp [h2] at h
      | error e2 =>
        obtain ⟨m2, rfl⟩ := prefixFromIpInt32_err _ hx _ h2
        simp only [h2, reportInvalidNetmask] at h
        cases h; rfl
  · simp [prefixFromIpString, hm, reportInvalidNetmask] at h
    subst h; rfl

theorem makeNetmaskStr_catch (bits : Nat) (s : List Char) (e : PyExc) (h : makeNetmaskStr bits s = .error e) :
    factoryCatches e = true := by
  unfold makeNetmaskStr at h
  split at h
  · cases hp : prefixFromPrefixString 32 s with
    | ok p => simp [makeNetmask4, hp] at h
    | error e' =>
      obtain ⟨m, rfl⟩ := prefixFromPrefixString_err 32 s _ hp
      simp only [makeNetmask4, hp] at h
      exact prefixFromIpString_catch s e h
  · obtain ⟨m, rfl⟩ := prefixFromPrefixString_err bits s _ h
    rfl

/-- A network built from a str raises only `AddressValueError`, `NetmaskValueError` or
`ValueError`. -/
theorem netInit_str_err (bits : Nat) (hb : IsVersion bits) (c : NetmaskCache) (hc : CacheOk bits c)
    (s : List Char) (strict : Bool) (e : PyExc) (h : netInit bits c (.one (.str s)) strict = .error e) :
    factoryCatches e = true ∨ ∃ m, e = .valueError m := by
  cases h1 : splitAddrPrefix bits (.one (.str s)) with
  | error e1 =>
    rw [(netInitSpec_proven bits hb c hc (.one (.str s)) strict (by simp [NArg.BytesOk, AObj.BytesOk])).1 e1 h1] at h
    cases h
    left
    have hne := split_ne_nil '/' s
    by_cases hl : 2 < (splitOn1 '/' s).length
    · simp [splitAddrPrefix, splitOptionalNetmask, hl, bind, Except.bind] at h1
      subst h1; rfl
    · exfalso
      revert h1
      simp only [splitAddrPrefix, splitOptionalNetmask, gt_iff_lt, hl, ↓reduceIte, bind, Except.bind]
      cases hs : splitOn1 '/' s with
      | nil => exact absurd hs hne
      | cons a t =>
        cases t with
        | nil => simp
        | cons b t' => cases t' <;> simp
  | ok r =>
    obtain ⟨addr, m⟩ := r
    have haddr : ∃ x, addr = .str x := by
      simp only [splitAddrPrefix, splitOptionalNetmask, bind, Except.bind] at h1
      split at h1
      · cases h1
      · split at h1 <;> simp at h1 <;> exact ⟨_, h1.1.symm⟩
    have hmask : m = .int bits ∨ ∃ y, m = .str y := by
      simp only [splitAddrPrefix, splitOptionalNetmask, bind, Except.bind] at h1
      split at h1
      · cases h1
      · split at h1 <;> simp at h1
        · exact Or.inr ⟨_, h1.2.symm⟩
        · exact Or.inl h1.2.symm
    obtain ⟨x, rfl⟩ := haddr
    cases h2 : addrInit bits (.str x) with
    | error e2 =>
      rw [(netInitSpec_proven bits hb c hc (.one (.str s)) strict (by simp [NArg.BytesOk, AObj.BytesOk])).2.1 _ m e2 h1 h2] at h
      cases h; exact Or.inl (addrInit_str_catch bits x _ h2)
    | ok r2 =>
      obtain ⟨ip, sc⟩ := r2
      cases h3 : (makeNetmaskCached bits c m).1 with
      | error e3 =>
        rw [(netInitSpec_proven bits hb c hc (.one (.str s)) strict (by simp [NArg.BytesOk, AObj.BytesOk])).2.2.2.1 _ m ip sc e3 h1 h2 h3] at h
        cases h
        left
        rcases hmask with rfl | ⟨y, rfl⟩
        · rw [mask_default bits c hc] at h3; cases h3
        · exact makeNetmaskStr_catch bits y _ h3
      | ok p =>
        rw [netInit_ok_eq bits c _ strict _ m ip sc p h1 h2 h3] at h
        split at h
        · split at h
          · cases h; exact Or.inr ⟨_, rfl⟩
          · cases h
        · cases h

theorem netInit_bits (bits : Nat) (c : NetmaskCache) (a : NArg) (strict : Bool) (n : Net)
    (h : netInit bits c a strict = .ok n) : n.bits = bits := by
  cases h1 : splitAddrPrefix bits a with
  | error e => simp [netInit, h1, bind, Except.bind] at h
  | ok r =>
    obtain ⟨addr, m⟩ := r
    cases h2 : addrInit bits addr with
    | error e => simp [netInit, h1, h2, bind, Except.bind] at h
    | ok r2 =>
      obtain ⟨ip, sc⟩ := r2
      cases h3 : (makeNetmaskCached bits c m).1 with
      | error e => simp [netInit, h1, h2, h3, bind, Except.bind] at h
      | ok p =>
        rw [netInit_ok_eq bits c a strict addr m ip sc p h1 h2 h3] at h
        revert h
        split <;> (try split) <;> intro h <;> first | (cases h; rfl) | cases h

/-- The shared int path of the three factories. -/
theorem tryBoth_int {α : Type} (v : Int) (f4 f6 : Nat × Option (List Char) → α) (k : String) :
    tryBoth ((addrInit 32 (.int v)).map f4) ((addrInit 128 (.int v)).map f6) ((fmtIntD v).map some) k =
      if 0 ≤ v ∧ v < 2 ^ 32 then .ok (f4 (v.toNat, none))
      else if 0 ≤ v ∧ v < 2 ^ 128 then .ok (f6 (v.toNat, none))
      else if 10 ^ 4300 ≤ v.natAbs then .error (.valueError intStrLimitMsg)
      else .error (.valueError s!"{v} does not appear to be an IPv4 or IPv6 {k}") := by
  have h4 := v4InitIntBytes_proven.1 v
  have h6 := v6InitIntBytes_proven.1 v
  have a4 : addrInit 32 (.int v) = (ipv4Init (.int v)).map (·, none) := rfl
  have a6 : addrInit 128 (.int v) = ipv6Init (.int v) := rfl
  rw [a4, a6]
  by_cases c1 : 0 ≤ v ∧ v < 2 ^ 32
  · have : ¬ (v < 0 ∨ 2 ^ 32 ≤ v) := by omega
    rw [h4, if_neg this, if_pos c1]; rfl
  · rw [if_neg c1]
    have e1 : v < 0 ∨ 2 ^ 32 ≤ v := by omega
    rw [h4, if_pos e1]
    by_cases c2 : 0 ≤ v ∧ v < 2 ^ 128
    · have e2 : ¬ (v < 0 ∨ 2 ^ 128 ≤ v) := by omega
      have hb : ¬ 10 ^ 4300 ≤ v.natAbs := by
        intro h; have := ge_pow128_of_tooLong h (by omega); omega
      have hv : ¬ v < 0 := by omega
      rw [h6, if_neg e2, if_pos c2, if_neg hb, if_neg hv]; rfl
    · rw [if_neg c2]
      have e2 : v < 0 ∨ 2 ^ 128 ≤ v := by omega
      rw [h6, if_pos e2]
      by_cases hb : 10 ^ 4300 ≤ v.natAbs
      · rw [if_pos hb, if_pos hb, if_pos hb]; rfl
      · have hT : intStrTooLong v = false := by
          cases h : intStrTooLong v
          · rfl
          · exact absurd ((intStrTooLong_iff v).1 h) hb
        rw [if_neg hb, if_neg hb, if_neg hb]
        by_cases hv : v < 0
        · rw [if_pos hv, if_pos hv]
          simp [tryBoth, Except.map, factoryCatches, fmtIntD, hT, notAppear, bind, Except.bind, String.append_assoc]
        · rw [if_neg hv, if_neg hv]
          simp [tryBoth, Except.map, factoryCatches, fmtIntD, hT, notAppear, bind, Except.bind, String.append_assoc]

/-! ## The factories -/

/-- `ip_address(address)`, :25-51 ("Raises: ValueError: if the *address* passed isn't either a v4
or a v6 address"), for every int, str and bytes argument and every object whose `str()` raises:
an int below `2**32` is IPv4 and one below `2**128` IPv6 ("integers less than 2**32 will be
considered to be IPv4 by default"); any other int raises `ValueError` naming it, except one past
the int/str digit limit, whose formatting raises the limit's `ValueError` first; a str is IPv4 if
`IPv4Address` reads it, else IPv6 if `IPv6Address` reads it (scope id kept), else
`ValueError(f'{address!r} does not appear to be an IPv4 or IPv6 address')`: no other exception
escapes; bytes of length 4 are IPv4, of length 16 IPv6, others the same `ValueError`; an exception
from `str()` propagates, unless it is itself an `AddressValueError` or `NetmaskValueError`. -/
def IpAddressSpec : Prop :=
  (∀ v : Int, ipAddress (.int v) =
    if 0 ≤ v ∧ v < 2 ^ 32 then .ok (32, v.toNat, none)
    else if 0 ≤ v ∧ v < 2 ^ 128 then .ok (128, v.toNat, none)
    else if 10 ^ 4300 ≤ v.natAbs then .error (.valueError intStrLimitMsg)
    else .error (.valueError s!"{v} does not appear to be an IPv4 or IPv6 address")) ∧
  (∀ s : List Char, ipAddress (.str s) =
    match ipv4Init (.str s) with
    | .ok ip => .ok (32, ip, none)
    | .error _ =>
      match ipv6Init (.str s) with
      | .ok (ip, sc) => .ok (128, ip, sc)
      | .error _ => notAppear (reprPlain s) "address") ∧
  (∀ b : List Nat, ipAddress (.bytes b) =
    if b.length = 4 then .ok (32, fromBytesBig b, none)
    else if b.length = 16 then .ok (128, fromBytesBig b, none)
    else .error (.valueError s!"{bytesRepr b} does not appear to be an IPv4 or IPv6 address")) ∧
  (∀ e : PyExc, ipAddress (.obj (.error e)) =
    if factoryCatches e then notAppear none "address" else .error e)

theorem ipAddressSpec_proven : IpAddressSpec := by
  refine ⟨fun v => ?_, fun s => ?_, fun b => ?_, fun e => ?_⟩
  · simp only [ipAddress, reprAObj]
    rw [tryBoth_int]
    simp only [String.append_assoc]; rfl
  · simp only [ipAddress, tryBoth, addrInit, ↓reduceIte, show ¬ (128 = 32) by decide, reprAObj]
    cases h4 : ipv4Init (.str s) with
    | ok ip => rfl
    | error e4 =>
      simp only [Except.map, ipv4Init_str_catch s e4 h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases h6 : ipv6Init (.str s) with
      | ok r => rfl
      | error e6 => simp [ipv6Init_str_catch s e6 h6, bind, Except.bind]
  · simp only [ipAddress, tryBoth, addrInit, ↓reduceIte, show ¬ (128 = 32) by decide, reprAObj]
    by_cases h4 : b.length = 4
    · simp [ipv4Init, checkPackedAddress, h4, bind, Except.bind, Except.map, pure, Except.pure]
    · rw [v4InitIntBytes_proven.2.2 b h4]
      by_cases h16 : b.length = 16
      · simp [h4, h16, Except.map, factoryCatches, v6InitIntBytes_proven.2.1 b h16]
      · rw [v6InitIntBytes_proven.2.2.2 b h16]
        simp [h4, h16, Except.map, factoryCatches, notAppear, bind, Except.bind]
  · simp only [ipAddress, tryBoth, addrInit, bind, Except.bind, Except.map, reprAObj]
    cases hc : factoryCatches e <;> simp [hc, notAppear]

/-- `ip_network(address, strict)`, :54-80 ("Raises: ValueError: if the string passed isn't
either a v4 or a v6 address. Or if the network has host bits set."), with `CacheOk` netmask
caches: for every str, the result is a valid IPv4 or IPv6 network and the only exception is a
`ValueError`; whatever the argument, an IPv4 network is returned when `IPv4Network` accepts it,
and a `ValueError` from `IPv4Network` (host bits, the digit limit) propagates without trying
IPv6; an int is the `/32` or `/128` network of the address `ip_address` gives, or the same
`ValueError`s with `network` in the message. -/
def IpNetworkOldSpec : Prop :=
  ∀ (c4 c6 : NetmaskCache), CacheOk 32 c4 → CacheOk 128 c6 → ∀ strict : Bool,
    (∀ s : List Char,
      (∀ n, ipNetwork c4 c6 (.one (.str s)) strict = .ok n → n.Valid ∧ (n.bits = 32 ∨ n.bits = 128)) ∧
      (∀ e, ipNetwork c4 c6 (.one (.str s)) strict = .error e → ∃ m, e = .valueError m)) ∧
    (∀ (a : NArg) n, netInit 32 c4 a strict = .ok n → ipNetwork c4 c6 a strict = .ok n) ∧
    (∀ (a : NArg) m, netInit 32 c4 a strict = .error (.valueError m) →
      ipNetwork c4 c6 a strict = .error (.valueError m)) ∧
    (∀ v : Int, ipNetwork c4 c6 (.one (.int v)) strict =
      if 0 ≤ v ∧ v < 2 ^ 32 then .ok ⟨32, v.toNat, 32, none⟩
      else if 0 ≤ v ∧ v < 2 ^ 128 then .ok ⟨128, v.toNat, 128, none⟩
      else if 10 ^ 4300 ≤ v.natAbs then .error (.valueError intStrLimitMsg)
      else .error (.valueError s!"{v} does not appear to be an IPv4 or IPv6 network"))

theorem ipNetworkOldSpec_proven : IpNetworkOldSpec := by
  intro c4 c6 hc4 hc6 strict
  have v32 : IsVersion 32 := Or.inl rfl
  have v128 : IsVersion 128 := Or.inr rfl
  refine ⟨fun s => ⟨fun n hn => ?_, fun e he => ?_⟩, fun a n hn => ?_, fun a m hm => ?_, fun v => ?_⟩
  · unfold ipNetwork tryBoth at hn
    split at hn
    · rename_i x hx
      cases hn
      exact ⟨(netInitSpec_proven 32 v32 c4 hc4 (.one (.str s)) strict (by simp [NArg.BytesOk, AObj.BytesOk])).2.2.2.2.2 _ hx, by
        have := netInit_bits 32 c4 _ strict _ hx; omega⟩
    · split at hn
      · cases hn
      · split at hn
        · rename_i x hx
          cases hn
          exact ⟨(netInitSpec_proven 128 v128 c6 hc6 (.one (.str s)) strict (by simp [NArg.BytesOk, AObj.BytesOk])).2.2.2.2.2 _ hx, by
            have := netInit_bits 128 c6 _ strict _ hx; omega⟩
        · split at hn
          · cases hn
          · simp [reprNArg, reprAObj, bind, Except.bind, notAppear] at hn
  · unfold ipNetwork tryBoth at he
    cases h4 : netInit 32 c4 (.one (.str s)) strict with
    | ok x => rw [h4] at he; cases he
    | error e4 =>
      rw [h4] at he
      rcases netInit_str_err 32 v32 c4 hc4 s strict e4 h4 with hc | hm
      · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he
        cases h6 : netInit 128 c6 (.one (.str s)) strict with
        | ok x => rw [h6] at he; cases he
        | error e6 =>
          rw [h6] at he
          rcases netInit_str_err 128 v128 c6 hc6 s strict e6 h6 with hc' | hm'
          · simp [hc', reprNArg, reprAObj, bind, Except.bind, notAppear] at he
            exact ⟨_, he.symm⟩
          · obtain ⟨m, rfl⟩ := hm'
            simp [factoryCatches] at he
            exact ⟨_, he.symm⟩
      · obtain ⟨m, rfl⟩ := hm
        simp [factoryCatches] at he
        exact ⟨_, he.symm⟩
  · simp [ipNetwork, tryBoth, hn]
  · simp [ipNetwork, tryBoth, hm, factoryCatches]
  · have d4 := (netInitSpec_proven 32 v32 c4 hc4 (.one (.int v)) strict trivial).2.2.1 (.int v) rfl
    have d6 := (netInitSpec_proven 128 v128 c6 hc6 (.one (.int v)) strict trivial).2.2.1 (.int v) rfl
    show tryBoth (netInit 32 c4 _ strict) (netInit 128 c6 _ strict) (reprNArg _) "network" = _
    rw [d4, d6]
    show tryBoth _ _ ((fmtIntD v).map some) _ = _
    rw [tryBoth_int]
    simp only [String.append_assoc]; rfl

theorem except_map_map {ε α β γ : Type} (x : Except ε α) (f : α → β) (g : β → γ) :
    (x.map f).map g = x.map (fun y => g (f y)) := by
  cases x <;> rfl

theorem ifaceInit_int (bits : Nat) (hb : IsVersion bits) (c : NetmaskCache) (hc : CacheOk bits c) (v : Int) :
    ifaceInit bits c (.one (.int v)) = (addrInit bits (.int v)).map fun (ip, sc) => (ip, sc, bits) := by
  rw [(ifaceInitSpec_proven bits hb c hc (.one (.int v)) (by simp [NArg.BytesOk, AObj.BytesOk])).1]
  simp only [splitAddrPrefix, bind, Except.bind, mask_default bits c hc]
  cases addrInit bits (.int v) <;> rfl

/-- `ip_interface(address)`, :83-114 ("Raises: ValueError: if the string passed isn't either a v4
or a v6 address"), with `CacheOk` netmask caches and bytes below 256: an int is the `/32` or `/128`
interface of the address `ip_address` gives, or the same `ValueError`s with `interface`; whatever
the argument, an IPv4 interface is returned when `IPv4Interface` accepts it; and every interface
returned is IPv4 or IPv6 with an address below `2**max_prefixlen` and a prefix length at most
`max_prefixlen`. -/
def IpInterfaceOldSpec : Prop :=
  ∀ (c4 c6 : NetmaskCache), CacheOk 32 c4 → CacheOk 128 c6 →
    (∀ v : Int, ipInterface c4 c6 (.one (.int v)) =
      if 0 ≤ v ∧ v < 2 ^ 32 then .ok (32, v.toNat, none, 32)
      else if 0 ≤ v ∧ v < 2 ^ 128 then .ok (128, v.toNat, none, 128)
      else if 10 ^ 4300 ≤ v.natAbs then .error (.valueError intStrLimitMsg)
      else .error (.valueError s!"{v} does not appear to be an IPv4 or IPv6 interface")) ∧
    (∀ (a : NArg) x, ifaceInit 32 c4 a = .ok x → ipInterface c4 c6 a = .ok (32, x)) ∧
    (∀ (a : NArg) r, a.BytesOk → ipInterface c4 c6 a = .ok r →
      (r.1 = 32 ∨ r.1 = 128) ∧ r.2.1 < 2 ^ r.1 ∧ r.2.2.2 ≤ r.1)

theorem ipInterfaceOldSpec_proven : IpInterfaceOldSpec := by
  intro c4 c6 hc4 hc6
  have v32 : IsVersion 32 := Or.inl rfl
  have v128 : IsVersion 128 := Or.inr rfl
  refine ⟨fun v => ?_, fun a x hx => ?_, fun a r ha hr => ?_⟩
  · show tryBoth _ _ (reprNArg _) "interface" = _
    rw [ifaceInit_int 32 v32 c4 hc4, ifaceInit_int 128 v128 c6 hc6]
    show tryBoth _ _ ((fmtIntD v).map some) _ = _
    rw [except_map_map, except_map_map, tryBoth_int]
    simp only [String.append_assoc]; rfl
  · simp [ipInterface, tryBoth, hx, Except.map]
  · unfold ipInterface tryBoth at hr
    cases h4 : ifaceInit 32 c4 a with
    | ok x =>
      rw [h4] at hr; simp only [Except.map, Except.ok.injEq] at hr; subst hr
      have := (ifaceInitSpec_proven 32 v32 c4 hc4 a ha).2 x.1 x.2.1 x.2.2 h4
      exact ⟨Or.inl rfl, this⟩
    | error e4 =>
      rw [h4] at hr
      simp only [Except.map] at hr
      split at hr
      · cases hr
      · cases h6 : ifaceInit 128 c6 a with
        | ok x =>
          rw [h6] at hr; simp only [Except.ok.injEq] at hr; subst hr
          have := (ifaceInitSpec_proven 128 v128 c6 hc6 a ha).2 x.1 x.2.1 x.2.2 h6
          exact ⟨Or.inr rfl, this⟩
        | error e6 =>
          rw [h6] at hr
          cases hf : factoryCatches e6
          · simp [hf] at hr
          · cases hrep : reprNArg a <;> simp [hf, hrep, bind, Except.bind, notAppear] at hr

end PyLean.Ipaddress
