import PyLean.Ipaddress.FactoryTop
import PyLean.Ipaddress.SpecialNet

/-!
The whole bodies of `ip_network` (:54-80) and `ip_interface` (:83-114), CPython 3.15.2
`Lib/ipaddress.py`, for every argument kind, and `_BaseNetwork.is_global` (:1087-1096) for every
IPv6 network.
-/

namespace PyLean.Ipaddress

open PyLean

/-- The text of the factories' `ValueError(f'{address!r} does not appear to be an IPv4 or IPv6
{kind}')` (:78-80, :112-114), written out per argument kind without the model's `reprNArg`:
an int (a `bool` is an int, `isinstance(address, int)`, and never reaches the message since `True`
and `False` are in range) is written in decimal, or the f-string's `repr` raises the digit-limit
`ValueError` past 4300 digits; bytes as `bytesRepr`; a str as `repr` where `reprPlain` renders it;
any other object and every tuple through an unrendered `repr` (`~`, compared by class). -/
def factoryMsg (kind : String) : NArg → Py String
  | .one (.int v) =>
    if 10 ^ 4300 ≤ v.natAbs then .error (.valueError intStrLimitMsg)
    else .ok (toString v ++ s!" does not appear to be an IPv4 or IPv6 {kind}")
  | .one (.bytes b) => .ok (bytesRepr b ++ s!" does not appear to be an IPv4 or IPv6 {kind}")
  | .one (.str s) =>
    .ok (match reprPlain s with
      | some r => r ++ s!" does not appear to be an IPv4 or IPv6 {kind}"
      | none => s!"~does not appear to be an IPv4 or IPv6 {kind}")
  | _ => .ok s!"~does not appear to be an IPv4 or IPv6 {kind}"

/-- The factories' control flow (:69-80, :103-114) written out: the IPv4 constructor's result is
returned; an `AddressValueError` or `NetmaskValueError` from it (and only those) moves on to the
IPv6 constructor, whose result is returned (`factoryCatches` is exactly those two classes, the
model having no subclasses of them); one of those two from IPv6 too gives the
`ValueError` with `msg`; any other exception from either constructor propagates unchanged. -/
def factorySem {α : Type} (v4 v6 : Py α) (msg : Py String) : Py α :=
  match v4 with
  | .ok x => .ok x
  | .error e =>
    if factoryCatches e then
      match v6 with
      | .ok x => .ok x
      | .error e' =>
        if factoryCatches e' then
          match msg with
          | .ok m => .error (.valueError m)
          | .error e'' => .error e''
        else .error e'
    else .error e

theorem reprNArg_notAppear {α : Type} (a : NArg) (kind : String) :
    (do let r ← reprNArg a; (notAppear r kind : Py α)) =
      match factoryMsg kind a with
      | .ok m => .error (.valueError m)
      | .error e'' => .error e'' := by
  cases a with
  | one x =>
    cases x with
    | int v =>
      simp only [reprNArg, reprAObj, fmtIntD, factoryMsg]
      by_cases hb : 10 ^ 4300 ≤ v.natAbs
      · have : intStrTooLong v = true := (intStrTooLong_iff v).2 hb
        simp [this, hb, bind, Except.bind, Except.map]
      · have : intStrTooLong v = false := by
          cases h : intStrTooLong v
          · rfl
          · exact absurd ((intStrTooLong_iff v).1 h) hb
        simp [this, hb, bind, Except.bind, Except.map, notAppear]
    | bytes b => simp [reprNArg, reprAObj, factoryMsg, bind, Except.bind, notAppear]
    | str s =>
      simp only [reprNArg, reprAObj, factoryMsg, bind, Except.bind, notAppear]
      cases reprPlain s <;> rfl
    | obj r => simp [reprNArg, reprAObj, factoryMsg, bind, Except.bind, notAppear]
  | tuple0 => simp [reprNArg, factoryMsg, bind, Except.bind, notAppear]
  | tuple1 _ => simp [reprNArg, factoryMsg, bind, Except.bind, notAppear]
  | tuple2 _ _ => simp [reprNArg, factoryMsg, bind, Except.bind, notAppear]
  | tupleMany _ => simp [reprNArg, factoryMsg, bind, Except.bind, notAppear]

theorem tryBoth_eq_sem {α : Type} (v4 v6 : Py α) (a : NArg) (kind : String) :
    tryBoth v4 v6 (reprNArg a) kind = factorySem v4 v6 (factoryMsg kind a) := by
  unfold tryBoth factorySem
  cases v4 with
  | ok x => rfl
  | error e =>
    cases hc : factoryCatches e
    · simp [hc]
    · cases v6 with
      | ok x => simp [hc]
      | error e' =>
        cases hc' : factoryCatches e'
        · simp [hc, hc']
        · simp only [hc, hc', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact reprNArg_notAppear a kind

/-- `ip_network(address, strict)`, :54-80, for every argument (int and bool, bytes, str, any other
object, and tuples of every length) and every `strict`, with `CacheOk` netmask caches: the result
is `factorySem` of `IPv4Network(address, strict)` and `IPv6Network(address, strict)` (`netInit`,
`NetInitSpec`) with the message `factoryMsg "network"`, so `IPv6Network` is tried exactly when
`IPv4Network` raises `AddressValueError` or `NetmaskValueError`, any other exception from either
(the host-bits `ValueError`, `str()` raising, `IndexError` for `()`, the unpacking `ValueError`)
propagates, and both rejecting gives `ValueError(f'{address!r} does not appear to be an IPv4 or
IPv6 network')`. Further, for every str the result is a valid IPv4 or IPv6 network or a
`ValueError` (no other class escapes), and an int has the closed form of `ip_address` with
`network`. -/
def IpNetworkSpec : Prop :=
  ∀ (c4 c6 : NetmaskCache), CacheOk 32 c4 → CacheOk 128 c6 → ∀ strict : Bool,
    (∀ a : NArg, ipNetwork c4 c6 a strict =
      factorySem (netInit 32 c4 a strict) (netInit 128 c6 a strict) (factoryMsg "network" a)) ∧
    (∀ s : List Char,
      (∀ n, ipNetwork c4 c6 (.one (.str s)) strict = .ok n → n.Valid ∧ (n.bits = 32 ∨ n.bits = 128)) ∧
      (∀ e, ipNetwork c4 c6 (.one (.str s)) strict = .error e → ∃ m, e = .valueError m)) ∧
    (∀ v : Int, ipNetwork c4 c6 (.one (.int v)) strict =
      if 0 ≤ v ∧ v < 2 ^ 32 then .ok ⟨32, v.toNat, 32, none⟩
      else if 0 ≤ v ∧ v < 2 ^ 128 then .ok ⟨128, v.toNat, 128, none⟩
      else if 10 ^ 4300 ≤ v.natAbs then .error (.valueError intStrLimitMsg)
      else .error (.valueError s!"{v} does not appear to be an IPv4 or IPv6 network"))

theorem ipNetworkSpec_proven : IpNetworkSpec := by
  intro c4 c6 hc4 hc6 strict
  have old := ipNetworkOldSpec_proven c4 c6 hc4 hc6 strict
  exact ⟨fun a => tryBoth_eq_sem _ _ a "network", old.1, old.2.2.2⟩

/-- `ip_interface(address)`, :83-114, for every argument kind, with `CacheOk` netmask caches: the
result is `factorySem` of `IPv4Interface(address)` and `IPv6Interface(address)` (`ifaceInit`,
`IfaceInitSpec`), tagged with the version, and the message `factoryMsg "interface"`: `IPv6Interface`
is tried exactly when `IPv4Interface` raises `AddressValueError` or `NetmaskValueError`, any other
exception propagates, both rejecting gives `ValueError(f'{address!r} does not appear to be an IPv4
or IPv6 interface')`; an int has the closed form of `ip_address` with `interface`; and every
interface returned (bytes below 256) is IPv4 or IPv6 with an address below `2**max_prefixlen` and a
prefix length at most `max_prefixlen`. -/
def IpInterfaceSpec : Prop :=
  ∀ (c4 c6 : NetmaskCache), CacheOk 32 c4 → CacheOk 128 c6 →
    (∀ a : NArg, ipInterface c4 c6 a =
      factorySem ((ifaceInit 32 c4 a).map fun (ip, sc, p) => (32, ip, sc, p))
        ((ifaceInit 128 c6 a).map fun (ip, sc, p) => (128, ip, sc, p)) (factoryMsg "interface" a)) ∧
    (∀ v : Int, ipInterface c4 c6 (.one (.int v)) =
      if 0 ≤ v ∧ v < 2 ^ 32 then .ok (32, v.toNat, none, 32)
      else if 0 ≤ v ∧ v < 2 ^ 128 then .ok (128, v.toNat, none, 128)
      else if 10 ^ 4300 ≤ v.natAbs then .error (.valueError intStrLimitMsg)
      else .error (.valueError s!"{v} does not appear to be an IPv4 or IPv6 interface")) ∧
    (∀ (a : NArg) r, a.BytesOk → ipInterface c4 c6 a = .ok r →
      (r.1 = 32 ∨ r.1 = 128) ∧ r.2.1 < 2 ^ r.1 ∧ r.2.2.2 ≤ r.1)

theorem ipInterfaceSpec_proven : IpInterfaceSpec := by
  intro c4 c6 hc4 hc6
  have old := ipInterfaceOldSpec_proven c4 c6 hc4 hc6
  exact ⟨fun a => tryBoth_eq_sem _ _ a "interface", old.1, old.2.2⟩

/-- `_BaseNetwork.is_global`, :1087-1096 (`return not self.is_private`), which `IPv6Network`
inherits (`IPv4Network` overrides it, `NetGlobal4Spec`): for every valid IPv6 network, of any
prefix length, `is_global` is true exactly when no block of `_private_networks` (:2382-2396) holds
both the network address and the last address `network + size - 1`, or some block of
`_private_networks_exceptions` (:2398-2405) holds one of them; so `is_private` and `is_global`
are complements ("True if the address is not reserved per iana-ipv6-special-registry"). -/
def NetGlobal6Spec : Prop :=
  ∀ n : Net, n.Valid → n.bits = 128 →
    netIsGlobal n = !(v6PrivateNets.any (fun p => p.mem n.addr && p.mem (n.addr + (n.size - 1))) &&
      v6PrivateExc.all (fun e => !e.mem n.addr && !e.mem (n.addr + (n.size - 1)))) ∧
    (netIsGlobal n = true ↔ netIsPrivate n = false)

theorem netGlobal6Spec_proven : NetGlobal6Spec := by
  intro n hv hb
  have hp := netPrivateSpec_proven n hv (Or.inr hb)
  refine ⟨?_, ?_⟩
  · rw [netIsGlobal, hp, hb]
    rfl
  · unfold netIsGlobal
    cases netIsPrivate n <;> simp

end PyLean.Ipaddress
