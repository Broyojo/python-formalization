import PyLean.Ipaddress.FactoryProps

/-!
End-to-end statements about construction (`Factory.lean`), CPython 3.15.2 `Lib/ipaddress.py`.
-/

namespace PyLean.Ipaddress

open PyLean

/-! ## `_split_optional_netmask` and `_split_addr_prefix` -/

/-- `_split_optional_netmask`, :153-158 ("split the netmask and raise AddressValueError if
needed"): a string without `/` is one part, one `/` splits it in two, and two or more raise
`AddressValueError`, whose message is `"Only one '/' permitted in " + repr(address)` for a str. -/
def SplitOptionalNetmaskSpec : Prop :=
  ∀ isStr : Bool,
    (∀ s, '/' ∉ s → splitOptionalNetmask s isStr = .ok [s]) ∧
    (∀ x y, '/' ∉ x → '/' ∉ y → splitOptionalNetmask (x ++ '/' :: y) isStr = .ok [x, y]) ∧
    (∀ x y z, '/' ∉ x → '/' ∉ y →
      ∃ m, splitOptionalNetmask (x ++ '/' :: (y ++ '/' :: z)) isStr = .error (.named "AddressValueError" m)) ∧
    (∀ s r, 2 < (splitOn1 '/' s).length → reprPlain s = some r →
      splitOptionalNetmask s true = .error (.named "AddressValueError" ("Only one '/' permitted in " ++ r)))

theorem splitOn1_len_ge (z : List Char) : 1 ≤ (splitOn1 '/' z).length := by
  have := split_ne_nil '/' z
  cases h : splitOn1 '/' z with
  | nil => exact absurd h this
  | cons _ _ => simp

theorem splitOptionalNetmaskSpec_proven : SplitOptionalNetmaskSpec := by
  intro isStr
  refine ⟨fun s hs => ?_, fun x y hx hy => ?_, fun x y z hx hy => ?_, fun s r hl hr => ?_⟩
  · simp [splitOptionalNetmask, split_nosep '/' s hs]
  · simp [splitOptionalNetmask, split_append '/' x y hx, split_nosep '/' y hy]
  · have hl : 2 < (splitOn1 '/' (x ++ '/' :: (y ++ '/' :: z))).length := by
      rw [split_append '/' x _ hx, split_append '/' y _ hy]
      have := splitOn1_len_ge z
      simp only [List.length_cons]; omega
    simp only [splitOptionalNetmask, hl, ↓reduceIte]
    exact ⟨_, rfl⟩
  · simp [splitOptionalNetmask, hl, hr]

/-- `cls._split_addr_prefix(address)`, :525-547, with the callers' unpacking: an int or bytes is
kept with the mask `max_prefixlen`; a str (or any other non-tuple, through `str()`) without `/` is
the address with mask `max_prefixlen`, `a/m` is the str pieces `a` and `m`, more `/`s raise
`AddressValueError`, and an exception from `str()` propagates; `(addr,)` gets mask
`max_prefixlen`, `(addr, mask)` is taken as is, `()` raises `IndexError` and a longer tuple
`ValueError`. -/
def SplitAddrPrefixSpec : Prop :=
  ∀ bits : Nat,
    (∀ v, splitAddrPrefix bits (.one (.int v)) = .ok (.int v, .int bits)) ∧
    (∀ b, splitAddrPrefix bits (.one (.bytes b)) = .ok (.bytes b, .int bits)) ∧
    (∀ s, '/' ∉ s → splitAddrPrefix bits (.one (.str s)) = .ok (.str s, .int bits) ∧
      splitAddrPrefix bits (.one (.obj (.ok s))) = .ok (.str s, .int bits)) ∧
    (∀ x y, '/' ∉ x → '/' ∉ y →
      splitAddrPrefix bits (.one (.str (x ++ '/' :: y))) = .ok (.str x, .str y) ∧
      splitAddrPrefix bits (.one (.obj (.ok (x ++ '/' :: y)))) = .ok (.str x, .str y)) ∧
    (∀ s, 2 < (splitOn1 '/' s).length →
      (∃ m, splitAddrPrefix bits (.one (.str s)) = .error (.named "AddressValueError" m)) ∧
      splitAddrPrefix bits (.one (.obj (.ok s))) = .error (.named "AddressValueError" "~Only one '/' permitted in")) ∧
    (∀ e, splitAddrPrefix bits (.one (.obj (.error e))) = .error e) ∧
    splitAddrPrefix bits .tuple0 = .error (.indexError "tuple index out of range") ∧
    (∀ a, splitAddrPrefix bits (.tuple1 a) = .ok (a, .int bits)) ∧
    (∀ a m, splitAddrPrefix bits (.tuple2 a m) = .ok (a, m)) ∧
    (∀ n, splitAddrPrefix bits (.tupleMany n) = .error (.valueError s!"too many values to unpack (expected 2, got {n})"))

theorem splitAddrPrefixSpec_proven : SplitAddrPrefixSpec := by
  intro bits
  have S := splitOptionalNetmaskSpec_proven
  refine ⟨fun _ => rfl, fun _ => rfl, fun s hs => ?_, fun x y hx hy => ?_, fun s hl => ?_,
    fun _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  · simp [splitAddrPrefix, (S true).1 s hs, (S false).1 s hs, bind, Except.bind]
  · simp [splitAddrPrefix, (S true).2.1 x y hx hy, (S false).2.1 x y hx hy, bind, Except.bind]
  · refine ⟨?_, ?_⟩
    · simp only [splitAddrPrefix, splitOptionalNetmask, hl, ↓reduceIte, bind, Except.bind]
      exact ⟨_, rfl⟩
    · simp [splitAddrPrefix, splitOptionalNetmask, hl, bind, Except.bind]

/-! ## Network and interface constructors -/

/-- The bytes invariant for the address object inside an argument. -/
def NArg.BytesOk : NArg → Prop
  | .one a | .tuple1 a | .tuple2 a _ => a.BytesOk
  | .tuple0 | .tupleMany _ => True

theorem splitAddrPrefix_bytesOk (bits : Nat) (a : NArg) (ha : a.BytesOk) (addr : AObj) (m : MaskArg)
    (h : splitAddrPrefix bits a = .ok (addr, m)) : addr.BytesOk := by
  cases a with
  | one o =>
    cases o with
    | int v => simp [splitAddrPrefix] at h; rw [← h.1]; trivial
    | bytes b => simp [splitAddrPrefix] at h; rw [← h.1]; exact ha
    | str s =>
      simp only [splitAddrPrefix, bind, Except.bind] at h
      split at h
      · cases h
      · split at h <;> simp at h <;> (try rw [← h.1]) <;> trivial
    | obj r =>
      simp only [splitAddrPrefix, bind, Except.bind] at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> simp at h <;> (try rw [← h.1]) <;> trivial
  | tuple0 => cases h
  | tuple1 o => simp [splitAddrPrefix] at h; rw [← h.1]; exact ha
  | tuple2 o mm => simp [splitAddrPrefix] at h; rw [← h.1]; exact ha
  | tupleMany n => cases h

/-- `IPv4Network.__init__` (:1499-1549) and `IPv6Network.__init__` (:2298-2344), for every argument
and every netmask cache `_make_netmask` filled (`CacheOk`), with the address object's bytes below
256. In source order: an error splitting the argument, an error making the network address, and
then an error making the mask propagate unchanged (so the address is checked before the mask);
when the mask is the default `max_prefixlen` (int, bytes, text without `/`, `(addr,)`) the network
is the address itself as a `/max_prefixlen` network, scope id kept; otherwise with prefix length
`p` and host bits set, `strict=True` raises `ValueError('... has host bits set')` and
`strict=False` masks them off (dropping the scope id); without host bits the address and its
scope id are kept. Every network built is valid (`Net.Valid`). -/
def NetInitSpec : Prop :=
  ∀ bits : Nat, IsVersion bits → ∀ c : NetmaskCache, CacheOk bits c → ∀ (a : NArg) (strict : Bool),
    a.BytesOk →
    (∀ e, splitAddrPrefix bits a = .error e → netInit bits c a strict = .error e) ∧
    (∀ addr m e, splitAddrPrefix bits a = .ok (addr, m) → addrInit bits addr = .error e →
      netInit bits c a strict = .error e) ∧
    (∀ addr, splitAddrPrefix bits a = .ok (addr, .int bits) →
      netInit bits c a strict = (addrInit bits addr).map fun (ip, sc) => ⟨bits, ip, bits, sc.map String.ofList⟩) ∧
    (∀ addr m ip sc e, splitAddrPrefix bits a = .ok (addr, m) → addrInit bits addr = .ok (ip, sc) →
      (makeNetmaskCached bits c m).1 = .error e → netInit bits c a strict = .error e) ∧
    (∀ addr m ip sc p, splitAddrPrefix bits a = .ok (addr, m) → addrInit bits addr = .ok (ip, sc) →
      (makeNetmaskCached bits c m).1 = .ok p →
      netInit bits c a true = (if ip &&& ipIntFromPrefix bits p = ip then .ok ⟨bits, ip, p, sc.map String.ofList⟩
        else .error (.valueError "~has host bits set")) ∧
      netInit bits c a false = .ok ⟨bits, ip &&& ipIntFromPrefix bits p, p,
        if ip &&& ipIntFromPrefix bits p = ip then sc.map String.ofList else none⟩) ∧
    (∀ n, netInit bits c a strict = .ok n → n.Valid)

theorem netInit_ok_eq (bits : Nat) (c : NetmaskCache) (a : NArg) (strict : Bool) (addr : AObj)
    (m : MaskArg) (ip : Nat) (sc : Option (List Char)) (p : Nat)
    (h1 : splitAddrPrefix bits a = .ok (addr, m)) (h2 : addrInit bits addr = .ok (ip, sc))
    (h3 : (makeNetmaskCached bits c m).1 = .ok p) :
    netInit bits c a strict = if ip &&& ipIntFromPrefix bits p ≠ ip then
      (if strict then .error (.valueError "~has host bits set") else .ok ⟨bits, ip &&& ipIntFromPrefix bits p, p, none⟩)
      else .ok ⟨bits, ip, p, sc.map String.ofList⟩ := by
  simp only [netInit, h1, h2, h3, bind, Except.bind, pure, Except.pure]
  by_cases hh : ip &&& ipIntFromPrefix bits p = ip
  · simp [hh]
  · cases strict <;> simp [hh, throw, throwThe, MonadExceptOf.throw]

theorem netInitSpec_proven : NetInitSpec := by
  intro bits hb c hc a strict ha
  have hb' : bits = 32 ∨ bits = 128 := hb
  refine ⟨fun e he => ?_, fun addr m e h1 h2 => ?_, fun addr h1 => ?_, fun addr m ip sc e h1 h2 h3 => ?_,
    fun addr m ip sc p h1 h2 h3 => ?_, fun n hn => ?_⟩
  · simp [netInit, he, bind, Except.bind]
  · simp [netInit, h1, h2, bind, Except.bind]
  · cases h2 : addrInit bits addr with
    | error e => simp [netInit, h1, h2, bind, Except.bind, Except.map]
    | ok r =>
      obtain ⟨ip, sc⟩ := r
      have hlt := addrInit_lt bits hb' addr (splitAddrPrefix_bytesOk bits a ha addr _ h1) ip sc h2
      rw [netInit_ok_eq bits c a strict addr _ ip sc bits h1 h2 (mask_default bits c hc)]
      simp [and_full bits ip hlt, Except.map]
  · simp [netInit, h1, h2, h3, bind, Except.bind]
  · rw [netInit_ok_eq bits c a true addr m ip sc p h1 h2 h3, netInit_ok_eq bits c a false addr m ip sc p h1 h2 h3]
    by_cases hh : ip &&& ipIntFromPrefix bits p = ip
    · simp [hh]
    · simp [hh]
  · cases h1 : splitAddrPrefix bits a with
    | error e => simp [netInit, h1, bind, Except.bind] at hn
    | ok r =>
      obtain ⟨addr, m⟩ := r
      cases h2 : addrInit bits addr with
      | error e => simp [netInit, h1, h2, bind, Except.bind] at hn
      | ok r2 =>
        obtain ⟨ip, sc⟩ := r2
        cases h3 : (makeNetmaskCached bits c m).1 with
        | error e => simp [netInit, h1, h2, h3, bind, Except.bind] at hn
        | ok p =>
          have hlt := addrInit_lt bits hb' addr (splitAddrPrefix_bytesOk bits a ha addr _ h1) ip sc h2
          have hp := mask_le bits c hc m p h3
          have hv := netInit_valid bits ip p hlt hp
          rw [netInit_ok_eq bits c a strict addr m ip sc p h1 h2 h3] at hn
          by_cases hh : ip &&& ipIntFromPrefix bits p = ip
          · simp only [hh, ne_eq, not_true_eq_false, ↓reduceIte, Except.ok.injEq] at hn
            subst hn
            exact ⟨hp, hlt, hv.2 hh⟩
          · simp only [hh, ne_eq, not_false_eq_true, ↓reduceIte] at hn
            cases strict
            · simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hn
              subst hn; exact hv.1
            · simp at hn

/-- `IPv4Interface.__init__` (:1415-1421) and `IPv6Interface.__init__` (:2209-2215), for every
argument and `CacheOk` cache: split, then the address, then the mask, each error propagating; the
inner `IPvXNetwork((addr, mask), strict=False)` never fails once these succeeded (it re-reads the
same address and mask, and `strict=False` masks host bits off), so the interface keeps the
address, its scope id and the prefix length, which is at most `max_prefixlen`. -/
def IfaceInitSpec : Prop :=
  ∀ bits : Nat, IsVersion bits → ∀ c : NetmaskCache, CacheOk bits c → ∀ a : NArg, a.BytesOk →
    ifaceInit bits c a = (do
      let (addr, mask) ← splitAddrPrefix bits a
      let (ip, sc) ← addrInit bits addr
      let p ← (makeNetmaskCached bits c mask).1
      pure (ip, sc, p)) ∧
    (∀ ip sc p, ifaceInit bits c a = .ok (ip, sc, p) → ip < 2 ^ bits ∧ p ≤ bits)

theorem ifaceInitSpec_proven : IfaceInitSpec := by
  intro bits hb c hc a ha
  have hb' : bits = 32 ∨ bits = 128 := hb
  have main : ifaceInit bits c a = (do
      let (addr, mask) ← splitAddrPrefix bits a
      let (ip, sc) ← addrInit bits addr
      let p ← (makeNetmaskCached bits c mask).1
      pure (ip, sc, p)) := by
    cases h1 : splitAddrPrefix bits a with
    | error e => simp [ifaceInit, h1, bind, Except.bind]
    | ok r =>
      obtain ⟨addr, m⟩ := r
      cases h2 : addrInit bits addr with
      | error e => simp [ifaceInit, h1, h2, bind, Except.bind]
      | ok r2 =>
        obtain ⟨ip, sc⟩ := r2
        have hs2 : splitAddrPrefix bits (.tuple2 addr m) = .ok (addr, m) := rfl
        cases h3 : (makeNetmaskCached bits c m).1 with
        | error e => simp [ifaceInit, netInit, h1, h2, h3, hs2, bind, Except.bind]
        | ok p =>
          simp only [ifaceInit, h1, h2, h3, bind, Except.bind]
          rw [netInit_ok_eq bits c _ false addr m ip sc p hs2 h2 h3]
          by_cases hh : ip &&& ipIntFromPrefix bits p ≠ ip <;> simp [hh, pure, Except.pure]
  refine ⟨main, fun ip sc p h => ?_⟩
  rw [main] at h
  cases h1 : splitAddrPrefix bits a with
  | error e => simp [h1, bind, Except.bind] at h
  | ok r =>
    obtain ⟨addr, m⟩ := r
    cases h2 : addrInit bits addr with
    | error e => simp [h1, h2, bind, Except.bind] at h
    | ok r2 =>
      obtain ⟨ip', sc'⟩ := r2
      cases h3 : (makeNetmaskCached bits c m).1 with
      | error e => simp [h1, h2, h3, bind, Except.bind] at h
      | ok p' =>
        simp only [h1, h2, h3, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨e1, e2, e3⟩ := h
        subst e1 e3
        exact ⟨addrInit_lt bits hb' addr (splitAddrPrefix_bytesOk bits a ha addr m h1) ip' sc' h2,
          mask_le bits c hc m p' h3⟩

end PyLean.Ipaddress
