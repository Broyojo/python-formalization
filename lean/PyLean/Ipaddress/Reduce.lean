import PyLean.Ipaddress.Text
import PyLean.Ipaddress.FactorySpec

/-!
`__reduce__` (pickle and `copy`), CPython 3.15.2 `Lib/ipaddress.py`: `_IPAddressBase.__reduce__`
(:549-550, `self.__class__, (str(self),)`), used by networks of both versions and, through
`__reduce__ = _IPAddressBase.__reduce__`, by `IPv4Interface` (:1458) and `IPv6Interface` (:2252);
`_BaseAddress.__reduce__` (:610-611, `self.__class__, (self._ip,)`), which only `IPv4Address` keeps;
`IPv6Address.__reduce__` (:2017-2018, `(self.__class__, (str(self),))`). Unpickling calls
`cls(*args)`, here `addrInit`, `netInit` (with any netmask cache and either `strict`, since networks
take `strict=True` by default) and `ifaceInit`.
-/

namespace PyLean.Ipaddress

open PyLean

/-- The argument `__reduce__` returns for an address: `_BaseAddress.__reduce__` (:610-611) for
IPv4, `self._ip`; `IPv6Address.__reduce__` (:2017-2018), `str(self)`. -/
def addrReduce (bits ip : Nat) (sc : Option (List Char)) : Py AObj :=
  if bits = 32 then .ok (.int ip) else (ipv6StrPy ip sc).map .str

/-- The argument of a network's `__reduce__`, `_IPAddressBase.__reduce__` (:549-550): `str(self)`. -/
def netReduce (n : Net) : Py NArg := (netStrPy n).map fun s => .one (.str s)

/-- The argument of an interface's `__reduce__`, `_IPAddressBase.__reduce__` by the aliases at
:1458 and :2252: `str(self)`, `IPv4Interface.__str__` or `IPv6Interface.__str__`. -/
def ifaceReduce (bits ip : Nat) (sc : Option (List Char)) (p : Nat) : Py NArg :=
  (ifaceStrPy bits ip sc p).map fun s => .one (.str s)

theorem splitOn1_nosep (sep : Char) (p : List Char) (h : sep ∉ p) : splitOn1 sep p = [p] := by
  induction p with
  | nil => simp [splitOn1]
  | cons c cs ih =>
    have hc : c ≠ sep := by intro e; subst e; simp at h
    have h' : sep ∉ cs := by intro m; exact h (by simp [m])
    simp [splitOn1, hc, ih h']

theorem splitOn1_two (sep : Char) (p t : List Char) (hp : sep ∉ p) (ht : sep ∉ t) :
    splitOn1 sep (p ++ sep :: t) = [p, t] := by
  induction p with
  | nil => simp [splitOn1, splitOn1_nosep sep t ht]
  | cons c cs ih =>
    have hc : c ≠ sep := by intro e; subst e; simp at hp
    have h' : sep ∉ cs := by intro m; exact hp (by simp [m])
    simp [splitOn1, hc, ih h']

theorem toString_toList (p : Nat) : (toString p).toList = Nat.toDigits 10 p := by
  simp [toString, Nat.repr]

theorem okNat_eq (r : Py Nat) (p : Nat) (h : okNat r p = true) : r = .ok p := by
  cases r with
  | error e => simp [okNat] at h
  | ok v => simp [okNat] at h; rw [h]

theorem parseOctet_facts (s : List Char) (d : Nat) (h : parseOctet s = .ok d) :
    s.length ≤ 3 ∧ digitsVal s = d := by
  unfold parseOctet at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h3
  split at h
  · cases h
  simp only at h
  split at h
  · cases h
  cases h; exact ⟨by omega, rfl⟩

/-- `cls(..., '/' + str(p))` reads the prefix `p` back, for `p <= max_prefixlen`, whatever the
cache holds (a str key never meets an int one). -/
theorem mask_digits (bits : Nat) (hb : IsVersion bits) (c : NetmaskCache) (p : Nat) (hp : p ≤ bits) :
    (makeNetmaskCached bits c (.str (Nat.toDigits 10 p))).1 = .ok p := by
  rcases hb with rfl | rfl
  · have := (maskRoundTrip_proven c p hp).1
    rw [toString_toList] at this
    exact okNat_eq _ _ this
  · obtain ⟨o1, o2, o3⟩ := octet_repr p (by omega)
    obtain ⟨l3, dv⟩ := parseOctet_facts _ _ o1
    rw [toString_toList] at o2 o3 l3 dv
    have hne : (Nat.toDigits 10 p).isEmpty = false := by
      cases h : Nat.toDigits 10 p with
      | nil => exact absurd h o3
      | cons _ _ => rfl
    have hl : ¬ (Nat.toDigits 10 p).length > intMaxStrDigits := by
      simp only [intMaxStrDigits]; omega
    simp only [makeNetmaskCached, makeNetmaskStr, show ¬ ((128 : Nat) = 32) by decide, ↓reduceIte,
      prefixFromPrefixString, o2, hne, hl, dv, hp]
    simp

theorem no_slash_digits (p : Nat) : '/' ∉ Nat.toDigits 10 p := by
  intro hm
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm
  revert this; decide

/-- A text the address class reads back holds no `/`: both classes refuse one first. -/
theorem no_slash_readback (bits : Nat) (hb : IsVersion bits) (t : List Char) (ip : Nat)
    (sc : Option (List Char)) (h : addrInit bits (.str t) = .ok (ip, sc)) : '/' ∉ t := by
  intro hm
  rcases hb with rfl | rfl
  · simp [addrInit, ipv4Init, hm, Except.map] at h
  · simp [addrInit, show ¬ ((128 : Nat) = 32) by decide, ipv6Init, ipv6InitStr, hm, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind] at h

theorem split_text (bits : Nat) (A : List Char) (p : Nat) (hA : '/' ∉ A) :
    splitAddrPrefix bits (.one (.str (slashNum A p))) = .ok (.str A, .str (Nat.toDigits 10 p)) := by
  have hs := splitOn1_two '/' A (Nat.toDigits 10 p) hA (no_slash_digits p)
  simp [splitAddrPrefix, splitOptionalNetmask, slashNum, hs, bind, Except.bind]

/-- `__reduce__` of networks, interfaces and addresses of both versions (pickle round trip: the
pickle module "reconstructs the object by calling `cls(*args)`"), for every valid network, every
interface and address (any `_ip`, prefix length up to `max_prefixlen`, any scope id the
constructors allow), every netmask cache and both values of `strict`: the argument is exactly
`str(self)` (the text `NetTextSpec`, `IfaceTextSpec` and `V6StrForm` pin) for networks, interfaces and
IPv6 addresses, and the int `_ip` for an IPv4 address; and calling the class on it rebuilds the
object: the same network address, prefix length and scope id; the same `_ip`, scope id and prefix
length. -/
def ReduceSpec : Prop :=
  (∀ n : Net, IsVersion n.bits → n.Valid → ScopeOk n.bits (scopeChars n.scope) →
    netReduce n = .ok (.one (.str (slashNum (addrText n.bits n.addr (scopeChars n.scope)) n.prefixlen))) ∧
    ∀ c strict, netInit n.bits c
      (.one (.str (slashNum (addrText n.bits n.addr (scopeChars n.scope)) n.prefixlen))) strict = .ok n) ∧
  (∀ bits ip (sc : Option String) p, IsVersion bits → ip < 2 ^ bits → p ≤ bits → ScopeOk bits (scopeChars sc) →
    ifaceReduce bits ip (scopeChars sc) p = .ok (.one (.str (slashNum (addrText bits ip (scopeChars sc)) p))) ∧
    ∀ c, ifaceInit bits c (.one (.str (slashNum (addrText bits ip (scopeChars sc)) p))) =
      .ok (ip, scopeChars sc, p)) ∧
  (∀ bits ip sc, IsVersion bits → ip < 2 ^ bits → ScopeOk bits sc →
    addrReduce bits ip sc = .ok (if bits = 32 then .int ip else .str (addrText bits ip sc)) ∧
    ∀ a, addrReduce bits ip sc = .ok a → addrInit bits a = .ok (ip, sc))

theorem net_eta (n : Net) : (⟨n.bits, n.addr, n.prefixlen, (scopeChars n.scope).map String.ofList⟩ : Net) = n := by
  cases n with
  | mk b a p s => cases s <;> simp [scopeChars]

theorem reduceSpec_proven : ReduceSpec := by
  refine ⟨fun n hb hv hsc => ?_, fun bits ip sc p hb hip hp hsc => ?_, fun bits ip sc hb hip hsc => ?_⟩
  · have ht := (netTextSpec_proven n hb hv).1
    have hra := ((netTextSpec_proven n hb hv).2.2.2.2 hsc).1
    refine ⟨by simp [netReduce, ht, Except.map], fun c strict => ?_⟩
    have hA := no_slash_readback n.bits hb _ _ _ hra
    rw [netInit_ok_eq n.bits c _ strict _ _ n.addr (scopeChars n.scope) n.prefixlen (split_text _ _ _ hA)
      hra (mask_digits n.bits hb c n.prefixlen hv.1)]
    have hand : n.addr &&& ipIntFromPrefix n.bits n.prefixlen = n.addr := by
      rw [SubnetsAux.and_ipIntFromPrefix hv.2.1 hv.1]
      exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hv.2.2)
    simp only [hand, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [net_eta]
  · have ht := (ifaceTextSpec_proven bits ip sc p hb hip hp).1
    have hra := ((ifaceTextSpec_proven bits ip sc p hb hip hp).2.2.2.2.2 hsc).1
    refine ⟨by simp [ifaceReduce, ht, Except.map], fun c => ?_⟩
    have hA := no_slash_readback bits hb _ _ _ hra
    have hsplit := split_text bits _ p hA
    have hm := mask_digits bits hb c p hp
    have hn := netInit_ok_eq bits c (.tuple2 (.str (addrText bits ip (scopeChars sc))) (.str (Nat.toDigits 10 p)))
      false _ _ ip (scopeChars sc) p rfl hra hm
    have hn' : ∃ n : Net, netInit bits c (.tuple2 (.str (addrText bits ip (scopeChars sc)))
        (.str (Nat.toDigits 10 p))) false = .ok n ∧ n.prefixlen = p := by
      rw [hn]
      by_cases hh : ip &&& ipIntFromPrefix bits p ≠ ip
      · rw [if_pos hh]; exact ⟨_, rfl, rfl⟩
      · rw [if_neg hh]; exact ⟨_, rfl, rfl⟩
    obtain ⟨n, hn1, hn2⟩ := hn'
    simp [ifaceInit, hsplit, hra, hn1, hn2, bind, Except.bind, pure, Except.pure]
  · have hpy : addrReduce bits ip sc = .ok (if bits = 32 then .int ip else .str (addrText bits ip sc)) := by
      rcases hb with rfl | rfl
      · rfl
      · have := addrStrPy_text 128 ip sc (Or.inr rfl) hip
        simp only [addrStrPy, show ¬ ((128 : Nat) = 32) by decide, ↓reduceIte] at this
        simp [addrReduce, this, Except.map]
    refine ⟨hpy, fun a ha => ?_⟩
    rw [hpy] at ha; cases ha
    rcases hb with rfl | rfl
    · have h0 : ¬ ((ip : Int) < 0) := by omega
      have h1 : ¬ ((ip : Int) > ((allOnes 32 : Nat) : Int)) := by
        simp only [allOnes]; omega
      rw [hsc.1 rfl]
      simp [addrInit, ipv4Init, checkIntAddress, h0, h1, Except.map]
    · exact addrText_readback 128 ip sc (Or.inr rfl) hip hsc

end PyLean.Ipaddress
