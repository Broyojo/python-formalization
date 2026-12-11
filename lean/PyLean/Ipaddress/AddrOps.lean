import PyLean.Ipaddress.Arith
import PyLean.Ipaddress.Compare
import PyLean.Ipaddress.Embedded
import PyLean.Ipaddress.Iface

/-!
Interface comparisons and reverse pointers, CPython 3.15.2 `Lib/ipaddress.py`:
`IPv4Interface.__eq__`/`__lt__` (:1431-1453), `IPv6Interface.__eq__`/`__lt__` (:2225-2247),
`_IPAddressBase.reverse_pointer` (:396-405) with `_BaseV4._reverse_pointer` (:1254-1261),
`_BaseV6._reverse_pointer` (:1886-1893) and `IPv6Address._reverse_pointer` (:1969-1978).
-/

namespace PyLean.Ipaddress

open PyLean

/-! ## Interface `__eq__` and `__lt__` -/

/-- `self == other` for an interface `self` with `max_prefixlen` `bits`, `_ip` `x`, (IPv6) scope id
`sx` and prefix length `px`, `IPv4Interface.__eq__` (:1431-1441) and `IPv6Interface.__eq__`
(:2225-2235), for every operand. `address_equal` is the address class's `__eq__` (:1432, :2226;
`addrEqOp`: `_BaseAddress.__eq__`, and for IPv6 `IPv6Address.__eq__`, which compares the scope ids);
`NotImplemented` or a false result is returned as it is (:1433-1434). Otherwise
`self.network == other.network` (:1436): two networks of one version, whose `__eq__` gives a bool
(`netEq`); an `other` without `network` (an address) raises `AttributeError`, which gives `False`
(:1437-1441). A network or an object without `_ip` never gets past `address_equal`. -/
def ifaceEqFull (bits x : Nat) (sx : Option String) (px : Nat) (o : Operand) : Py (Option Bool) := do
  let addressEqual ← addrEqOp bits x sx o
  match addressEqual with
  | none => return none
  | some false => return some false
  | some true =>
    match o with
    | .iface b y sy py => return some (netEq (ifaceNet bits x sx px) (ifaceNet b y sy py))
    | .addr _ _ _ | .net _ | .other _ => return some false

/-- `self < other` for an interface, `IPv4Interface.__lt__` (:1443-1453) and `IPv6Interface.__lt__`
(:2237-2247), for every operand: `address_less` is `_BaseAddress.__lt__(self, other)` (:1444, :2238;
`addrLtOp`), whose `TypeError` for another version propagates and whose `NotImplemented` is
returned (:1445-1446); then `self.network < other.network or self.network == other.network and
address_less` (:1448-1449), two networks of one version; an `other` without `network` (an address)
raises `AttributeError`, which gives `False` (:1450-1453). -/
def ifaceLtFull (bits x : Nat) (sx : Option String) (px : Nat) (o : Operand) : Py (Option Bool) := do
  let addressLess ← addrLtOp bits x o
  match addressLess with
  | none => return none
  | some al =>
    match o with
    | .iface b y sy py =>
      let n1 := ifaceNet bits x sx px
      let n2 := ifaceNet b y sy py
      return some (netLt n1 n2 || (netEq n1 n2 && al))
    | .addr _ _ _ | .net _ | .other _ => return some false

theorem versionOf_inj {bits b : Nat} (hb : IsVersion bits) (h : versionOf b = versionOf bits) :
    b = bits := by
  rcases hb with rfl | rfl <;> unfold versionOf at h <;> split at h <;> (try split at h) <;> simp_all

theorem ifaceEqFull_iface (bits x : Nat) (sx : Option String) (px y : Nat) (sy : Option String)
    (py : Nat) : ifaceEqFull bits x sx px (.iface bits y sy py) =
      .ok (some (addrEq bits x sx y sy && netEq (ifaceNet bits x sx px) (ifaceNet bits y sy py))) := by
  unfold ifaceEqFull addrEqOp addrEq
  cases h1 : (x == y) <;> cases h2 : (sx == sy) <;> by_cases h6 : versionOf bits = 6 <;>
    simp [h1, h2, h6, bind, Except.bind, pure, Except.pure]

/-- `==` and `<` of interfaces (`IPv4Interface.__eq__`/`__lt__` :1431-1453,
`IPv6Interface.__eq__`/`__lt__` :2225-2247), for every IPv4 or IPv6 interface (any `_ip`, scope id
and prefix length up to `max_prefixlen`) and every operand. With `n1` the receiver's `network` and
`n2` the operand's: against an interface of its version, `==` holds exactly when the addresses are
equal (for IPv6 with their scope ids) and so are the networks (network address, IPv6 scope id of
the network address, prefix length), and `<` is lexicographic on the network address, then (equal
network addresses, scope ids included) the prefix length, then the address; against an address of
its version `==` and `<` are both `False` ("the unassociated address is considered less than all
interfaces", :1452, and never equal to one, :1438-1440); against an address or interface of the
other version `==` is `False` and `<` raises `TypeError`; against a network or an object without
`_ip` both return `NotImplemented`. -/
def IfaceCompareSpec : Prop :=
  ∀ bits x sx px, IsVersion bits → px ≤ bits →
    (∀ n ty, ifaceEqFull bits x sx px (.net n) = .ok none ∧
      ifaceEqFull bits x sx px (.other ty) = .ok none ∧
      ifaceLtFull bits x sx px (.net n) = .ok none ∧ ifaceLtFull bits x sx px (.other ty) = .ok none) ∧
    (∀ b y sy py, versionOf b ≠ versionOf bits →
      ifaceEqFull bits x sx px (.addr b y sy) = .ok (some false) ∧
      ifaceEqFull bits x sx px (.iface b y sy py) = .ok (some false) ∧
      ifaceLtFull bits x sx px (.addr b y sy) = .error (.typeError "~are not of the same version") ∧
      ifaceLtFull bits x sx px (.iface b y sy py) = .error (.typeError "~are not of the same version")) ∧
    (∀ b y sy, versionOf b = versionOf bits →
      ifaceEqFull bits x sx px (.addr b y sy) = .ok (some false) ∧
      ifaceLtFull bits x sx px (.addr b y sy) = .ok (some false)) ∧
    (∀ b y sy py, versionOf b = versionOf bits → py ≤ bits →
      let n1 := ifaceNet bits x sx px
      let n2 := ifaceNet b y sy py
      ifaceEqFull bits x sx px (.iface b y sy py) =
        .ok (some (decide ((x = y ∧ (versionOf bits = 6 → sx = sy)) ∧
          n1.addr = n2.addr ∧ px = py ∧ (versionOf bits = 6 → n1.scope = n2.scope)))) ∧
      ifaceLtFull bits x sx px (.iface b y sy py) =
        .ok (some (decide (n1.addr < n2.addr ∨ ((n1.addr = n2.addr ∧
          (versionOf bits = 6 → n1.scope = n2.scope)) ∧ (px < py ∨ (px = py ∧ x < y)))))))

theorem ifaceCompareSpec_proven : IfaceCompareSpec := by
  intro bits x sx px hb hpx
  refine ⟨fun n ty => ⟨rfl, rfl, rfl, rfl⟩, fun b y sy py hv => ?_, fun b y sy hv => ?_,
    fun b y sy py hv hpy => ?_⟩
  · have hv' : versionOf bits ≠ versionOf b := fun h => hv h.symm
    have hf : (versionOf bits == versionOf b) = false := by simpa using hv'
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [ifaceEqFull, ifaceLtFull, addrEqOp, addrLtOp, hv', hf, bind, Except.bind, pure,
        Except.pure] <;> split <;> simp_all
  · have hv' : ¬ versionOf bits ≠ versionOf b := fun h => h hv.symm
    refine ⟨?_, ?_⟩
    · unfold ifaceEqFull addrEqOp
      cases h1 : (x == y) <;> cases h2 : (sx == sy) <;> by_cases h6 : versionOf bits = 6 <;>
        simp [h1, h2, h6, hv, bind, Except.bind, pure, Except.pure]
    · simp [ifaceLtFull, addrLtOp, hv', bind, Except.bind, pure, Except.pure]
  · obtain rfl := versionOf_inj hb hv
    have hn : ∀ a s p, (ifaceNet b a s p).bits = b := fun _ _ _ => rfl
    have hp1 : (ifaceNet b x sx px).prefixlen ≤ (ifaceNet b x sx px).bits := hpx
    have hp2 : (ifaceNet b y sy py).prefixlen ≤ (ifaceNet b y sy py).bits := hpy
    refine ⟨?_, ?_⟩
    · rw [ifaceEqFull_iface]
      congr 2
      rw [Bool.eq_iff_iff, Bool.and_eq_true, addrEq_iff,
        netEq_iff (ifaceNet b x sx px) (ifaceNet b y sy py) rfl hp1 hp2, decide_eq_true_iff]
      rfl
    · simp only [ifaceLtFull, addrLtOp, ne_eq, not_true_eq_false, ↓reduceIte, bind, Except.bind,
        pure, Except.pure]
      congr 2
      have l1 := netLt_iff b (ifaceNet b x sx px).addr px (ifaceNet b y sy py).addr py
        (ifaceNet b x sx px).scope (ifaceNet b y sy py).scope hpx hpy
      have l2 := netEq_iff (ifaceNet b x sx px) (ifaceNet b y sy py) rfl hp1 hp2
      rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, l2, addrLt_iff]
      rw [show netLt (ifaceNet b x sx px) (ifaceNet b y sy py) =
        netLt ⟨b, (ifaceNet b x sx px).addr, px, (ifaceNet b x sx px).scope⟩
          ⟨b, (ifaceNet b y sy py).addr, py, (ifaceNet b y sy py).scope⟩ from rfl, l1]
      simp only [show (ifaceNet b x sx px).prefixlen = px from rfl,
        show (ifaceNet b y sy py).prefixlen = py from rfl, hn]
      constructor
      · rintro ((h | ⟨hE, hp⟩) | ⟨⟨ha, hp, hs⟩, hxy⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hE, Or.inl hp⟩
        · exact Or.inr ⟨⟨ha, hs⟩, Or.inr ⟨hp, hxy⟩⟩
      · rintro (h | ⟨hE, hp | ⟨hp, hxy⟩⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨hE, hp⟩)
        · exact Or.inr ⟨⟨hE.1, hp, hE.2⟩, hxy⟩

/-! ## Reverse pointers -/

/-- The 32 hexadecimal digits of `'%032x' % ip` for `ip < 2**128`, most significant first. -/
def nibbles (ip : Nat) : List Char :=
  (List.range 32).map (fun i => Nat.digitChar (ip / 2 ^ (4 * (31 - i)) % 16))

/-- `f"{v:008x}"` (:1976) for `v < 2**32`: eight hexadecimal digits, zero-padded. -/
def hex8 (v : Nat) : List Char :=
  (List.range 8).map (fun i => Nat.digitChar (v / 2 ^ (4 * (7 - i)) % 16))

/-- `'.'.join(s[::-1].replace(':', '')) + '.ip6.arpa'` (:1892-1893, :1977-1978): the characters of
`s` reversed, colons removed, joined by dots. -/
def revPtr6 (s : List Char) : List Char :=
  List.intercalate ['.'] ((s.reverse.filter (· != ':')).map (fun c => [c])) ++ ".ip6.arpa".toList

/-- `self.reverse_pointer`, :396-405 (`return self._reverse_pointer()`), for an object of either
version (`bits` 32 or 128) of kind `kind`, with `_ip` `ip` (the network address for a network),
prefix length `p` and (IPv6) scope id `scope`. IPv4: `_BaseV4._reverse_pointer` (:1254-1261,
`reversePointer4`). An `IPv6Network` has only `_BaseV6._reverse_pointer` (:1886-1893), on
`self.exploded` (`explode`, which re-parses `str(self.network_address)`, scope id included).
`IPv6Address` and `IPv6Interface` (which inherits it) use `IPv6Address._reverse_pointer`
(:1969-1978): outside `::ffff:0:0/96` the base method on `self.exploded`; inside it the first 30
characters of `_BaseV6._explode_shorthand_ip_string()` (`baseExplode`: the six leading groups and
their colons, so no scope id or prefix survives) followed by `ipv4_mapped._ip` as eight hex digits. -/
def reversePointer (bits : Nat) (kind : V6Kind) (ip p : Nat) (scope : Option (List Char)) :
    Py (List Char) :=
  if bits = 32 then .ok (reversePointer4 kind ip p)
  else match kind with
    | .network => revPtr6 <$> explode .network ip p scope
    | .address | .interface =>
      match ipv4Mapped ip with
      | none => revPtr6 <$> explode kind ip p scope
      | some v4 => do
        let raw ← baseExplode kind ip p scope
        pure (revPtr6 (raw.take 30 ++ hex8 v4))

/-- The RFC 3596 2.5 name of a 128-bit `ip`, its 32 nibbles in reverse order each followed by a dot,
then `ip6.arpa`, preceded by the characters `pre`, each followed by a dot too. -/
def ip6Arpa (pre : List Char) (ip : Nat) : List Char :=
  List.intercalate ['.'] ((pre ++ (nibbles ip).reverse).map (fun c => [c])) ++ ".ip6.arpa".toList

/-- `'%' + scope_id` when the scope id is set and non-empty (`addScope`, :1880-1881). -/
def scopeSfx : Option (List Char) → List Char
  | some sc => if sc.isEmpty then [] else '%' :: sc
  | none => []

theorem addScope_eq (s : List Char) (sc : Option (List Char)) : addScope s sc = s ++ scopeSfx sc := by
  cases sc with
  | none => simp [addScope, scopeSfx]
  | some x => by_cases h : x.isEmpty <;> simp [addScope, scopeSfx, h]

theorem digitChar_ne (n : Nat) : Nat.digitChar n ≠ ':' := by
  by_cases h : n < 16
  · exact (by decide : ∀ k, k < 16 → Nat.digitChar k ≠ ':') n h
  · rw [Nat.digitChar_eq_star.mpr (by omega)]; decide

theorem filter_noColon (l : List Char) (h : ∀ c ∈ l, c ≠ ':') : l.filter (· != ':') = l :=
  List.filter_eq_self.mpr (fun c hc => by simpa using h c hc)

theorem filter_intercalate_colon : ∀ (L : List (List Char)), (∀ l ∈ L, ∀ c ∈ l, c ≠ ':') →
    (List.intercalate [':'] L).filter (· != ':') = L.flatten
  | [], _ => rfl
  | [a], h => by rw [List.intercalate_singleton, filter_noColon a (h a (by simp))]; simp
  | a :: b :: zs, h => by
    rw [List.intercalate_cons_cons, List.filter_append, List.filter_append,
      filter_noColon a (h a (by simp)), filter_intercalate_colon (b :: zs) (fun l hl => h l (by simp [hl]))]
    simp

theorem hextet_noColon (v : Nat) : ∀ c ∈ hextet v, c ≠ ':' := by
  intro c hc
  simp only [hextet, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> exact digitChar_ne _

theorem hex8_noColon (v : Nat) : ∀ c ∈ hex8 v, c ≠ ':' := by
  intro c hc
  simp only [hex8, List.mem_map] at hc
  obtain ⟨_, _, rfl⟩ := hc
  exact digitChar_ne _

theorem shift_and (ip k : Nat) : (ip >>> k) &&& 0xffff = ip / 2 ^ k % 65536 := by
  rw [Nat.shiftRight_eq_div_pow, show (0xffff : Nat) = 2 ^ 16 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

theorem nib3 (a s : Nat) : a / 2 ^ s % 65536 / 4096 % 16 = a / 2 ^ (s + 12) % 16 := by
  rw [show (65536 : Nat) = 4096 * 16 from rfl, Nat.mod_mul_right_div_self, Nat.mod_mod,
    Nat.div_div_eq_div_mul, Nat.pow_add]

theorem nib2 (a s : Nat) : a / 2 ^ s % 65536 / 256 % 16 = a / 2 ^ (s + 8) % 16 := by
  rw [show (65536 : Nat) = 256 * 256 from rfl, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 256), Nat.div_div_eq_div_mul, Nat.pow_add]

theorem nib1 (a s : Nat) : a / 2 ^ s % 65536 / 16 % 16 = a / 2 ^ (s + 4) % 16 := by
  rw [show (65536 : Nat) = 16 * 4096 from rfl, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 4096), Nat.div_div_eq_div_mul, Nat.pow_add]

theorem nib0 (a s : Nat) : a / 2 ^ s % 65536 % 16 = a / 2 ^ (s + 0) % 16 := by
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 65536)]; rfl

theorem hextets_eq (ip : Nat) : hextets ip = [ip / 2 ^ 112 % 65536, ip / 2 ^ 96 % 65536,
    ip / 2 ^ 80 % 65536, ip / 2 ^ 64 % 65536, ip / 2 ^ 48 % 65536, ip / 2 ^ 32 % 65536,
    ip / 2 ^ 16 % 65536, ip / 2 ^ 0 % 65536] := by
  simp only [hextets, shift_and]
  rfl

/-- The 32 nibbles are the four hex digits of each of the eight groups. -/
theorem nibbles_flat (ip : Nat) : nibbles ip = ((hextets ip).map hextet).flatten := by
  rw [hextets_eq]
  simp only [List.map_cons, List.map_nil, hextet, List.flatten_cons, List.flatten_nil,
    List.cons_append, List.nil_append, List.append_nil, nib3, nib2, nib1, nib0]
  rfl

theorem explodedHex_noColon (ip : Nat) : ∀ l ∈ (hextets ip).map hextet, ∀ c ∈ l, c ≠ ':' := by
  intro l hl
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
  exact hextet_noColon v

/-- The hex digits `exploded` prints are the nibbles of the address. -/
theorem explodedHex_filter (ip : Nat) : (explodedHex ip).filter (· != ':') = nibbles ip := by
  rw [explodedHex, filter_intercalate_colon _ (explodedHex_noColon ip), nibbles_flat]

theorem explodedHex_length (ip : Nat) : (explodedHex ip).length = 39 := by
  unfold explodedHex; rw [hextets_eq]; rfl

theorem explodedHex_take30 (ip : Nat) :
    (explodedHex ip).take 30 = List.intercalate [':'] (((hextets ip).take 6).map hextet) ++ [':'] := by
  unfold explodedHex; rw [hextets_eq]; rfl

theorem take30_hex8 (ip : Nat) (t : List Char) :
    ((explodedHex ip ++ t).take 30 ++ hex8 (ip &&& 0xFFFFFFFF)).filter (· != ':') = nibbles ip := by
  have hm : ip &&& 0xFFFFFFFF = ip % 2 ^ 32 := by
    rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hl : (((hextets ip).take 6).map hextet).flatten ++ hex8 (ip % 2 ^ 32) = nibbles ip := by
    rw [nibbles_flat, hextets_eq]
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, hextet, hex8,
      List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil,
      List.range, List.range.loop, List.cons.injEq, true_and, Nat.reducePow, Nat.reduceMul,
      Nat.reduceSub, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> congr 1 <;> omega
  rw [List.take_append_of_le_length (by rw [explodedHex_length]; decide), explodedHex_take30,
    List.filter_append, List.filter_append, hm, filter_noColon _ (hex8_noColon _),
    filter_intercalate_colon _ (fun l hl => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
      exact hextet_noColon v)]
  simpa using hl

theorem revPtr6_split (s t : List Char) :
    revPtr6 (s ++ t) = List.intercalate ['.']
      (((t.reverse.filter (· != ':')) ++ (s.filter (· != ':')).reverse).map (fun c => [c])) ++
      ".ip6.arpa".toList := by
  simp [revPtr6, List.reverse_append, List.filter_append, List.filter_reverse]

/-- `reverse_pointer` (:396-405, "The name of the reverse DNS pointer for the IP address, e.g.
'1.0.0.127.in-addr.arpa', '1.0.0.0...8.b.d.0.1.0.0.2.ip6.arpa'"), for every IPv4 and IPv6 address,
interface and network. IPv4 (`reversePointer4`, proven in `ReversePointer4Spec`): the text split
on dots and reversed. IPv6, for every `_ip` below `2**128`, prefix length and scope id: the 32
nibbles of `_ip` in reverse order, dot-separated, then `ip6.arpa` (RFC 3596 2.5), preceded by
whatever `exploded` appends after the 32 digits, read backwards without colons: for an address
outside `::ffff:0:0/96` its `%scope_id` (`0.h.t.e.%.` for `eth0`), for such an interface
`%scope_id/prefixlen`, for an unscoped network `/prefixlen` (`4.6./.`); an IPv4-mapped address or
interface gets the plain name, its scope id and prefix dropped; a scoped network re-parses
`str(network_address)` with its `%` (:1868-1869, :1875), which `_ip_int_from_string` refuses with
`AddressValueError` (`IPv6Network('2001:db8::%e/64').reverse_pointer`), and if it ever accepted
the text the name would be that of the address it read. -/
def ReversePointerSpec : Prop :=
  (∀ kind ip p, reversePointer 32 kind ip p none = .ok (reversePointer4 kind ip p)) ∧
  ∀ ip p (scope : Option (List Char)), ip < 2 ^ 128 →
    reversePointer 128 .address ip p scope =
      .ok (match ipv4Mapped ip with
        | none => ip6Arpa ((scopeSfx scope).reverse.filter (· != ':')) ip
        | some _ => ip6Arpa [] ip) ∧
    reversePointer 128 .interface ip p scope =
      .ok (match ipv4Mapped ip with
        | none => ip6Arpa ((scopeSfx scope ++ '/' :: Nat.toDigits 10 p).reverse.filter (· != ':')) ip
        | some _ => ip6Arpa [] ip) ∧
    (scopeSfx scope = [] →
      reversePointer 128 .network ip p scope =
        .ok (ip6Arpa (('/' :: Nat.toDigits 10 p).reverse.filter (· != ':')) ip)) ∧
    (∀ r, reversePointer 128 .network ip p scope = .ok r →
      ∃ n, ipIntFromString6 (ipv6Str ip scope) = .ok n ∧
        r = ip6Arpa (('/' :: Nat.toDigits 10 p).reverse.filter (· != ':')) n) ∧
    (∀ e, reversePointer 128 .network ip p scope = .error e → ∃ m, e = .named "AddressValueError" m)

theorem be_addr (ip p : Nat) (scope : Option (List Char)) (h : ip < 2 ^ 128) :
    baseExplode .address ip p scope = .ok (explodedHex ip ++ scopeSfx scope) := by
  obtain ⟨a1, a2⟩ := plain_reparse ip h
  simp [baseExplode, explodeIpStr, a1, a2, addScope_eq, bind, Except.bind, pure, Except.pure]

theorem be_iface (ip p : Nat) (scope : Option (List Char)) (h : ip < 2 ^ 128) :
    baseExplode .interface ip p scope =
      .ok (explodedHex ip ++ (scopeSfx scope ++ '/' :: Nat.toDigits 10 p)) := by
  obtain ⟨s1, s2⟩ := str_reparse ip h
  simp [baseExplode, explodeIpStr, s1, s2, addScope_eq, withPrefix, bind, Except.bind, pure,
    Except.pure]

theorem ipv6Str_eq (ip : Nat) (sc : Option (List Char)) : ipv6Str ip sc = base6 ip ++ scopeSfx sc := by
  cases sc with
  | none => simp [ipv6Str, base6, scopeSfx]
  | some x => by_cases h : x.isEmpty <;> simp [ipv6Str, base6, scopeSfx, h]

theorem net_explode (ip p : Nat) (scope : Option (List Char)) (h : ip < 2 ^ 128) :
    explode .network ip p scope =
      (ipIntFromString6 (ipv6Str ip scope)).map (fun n => explodedHex n ++ '/' :: Nat.toDigits 10 p) := by
  simp only [explode, baseExplode, explodeIpStr, ipv6StrPy_eq ip h, bind, Except.bind, ↓reduceIte]
  cases ipIntFromString6 (ipv6Str ip scope) <;> rfl

theorem revPtr6_mapped (ip : Nat) (t : List Char) :
    revPtr6 ((explodedHex ip ++ t).take 30 ++ hex8 (ip &&& 0xFFFFFFFF)) = ip6Arpa [] ip := by
  unfold revPtr6 ip6Arpa
  rw [List.filter_reverse, take30_hex8]
  rfl

theorem revPtr6_hex (n : Nat) (t : List Char) :
    revPtr6 (explodedHex n ++ t) = ip6Arpa (t.reverse.filter (· != ':')) n := by
  rw [revPtr6_split, explodedHex_filter]; rfl

theorem reversePointerSpec_proven : ReversePointerSpec := by
  refine ⟨fun _ _ _ => rfl, fun ip p scope hip => ?_⟩
  have h128 : ¬ (128 = 32) := by decide
  obtain ⟨s1, s2⟩ := str_reparse ip hip
  refine ⟨?_, ?_, fun hs => ?_, fun r hr => ?_, fun e he => ?_⟩
  · simp only [reversePointer, h128, ↓reduceIte]
    cases hm : ipv4Mapped ip with
    | none =>
      simp only [explode, hm, be_addr ip p scope hip]
      exact congrArg Except.ok (revPtr6_hex ip _)
    | some v4 =>
      have hv : v4 = ip &&& 0xFFFFFFFF := by
        unfold ipv4Mapped at hm; split at hm <;> simp_all
      subst hv
      simp only [be_addr ip p scope hip, bind, Except.bind, pure, Except.pure]
      exact congrArg Except.ok (revPtr6_mapped ip _)
  · simp only [reversePointer, h128, ↓reduceIte]
    cases hm : ipv4Mapped ip with
    | none =>
      simp only [explode, hm, be_iface ip p scope hip]
      exact congrArg Except.ok (revPtr6_hex ip _)
    | some v4 =>
      have hv : v4 = ip &&& 0xFFFFFFFF := by
        unfold ipv4Mapped at hm; split at hm <;> simp_all
      subst hv
      simp only [be_iface ip p scope hip, bind, Except.bind, pure, Except.pure]
      exact congrArg Except.ok (revPtr6_mapped ip _)
  · simp only [reversePointer, h128, ↓reduceIte, net_explode ip p scope hip, ipv6Str_eq, hs,
      List.append_nil, s2]
    exact congrArg Except.ok (revPtr6_hex ip _)
  · simp only [reversePointer, h128, ↓reduceIte, net_explode ip p scope hip] at hr
    cases hq : ipIntFromString6 (ipv6Str ip scope) with
    | error e => rw [hq] at hr; cases hr
    | ok n =>
      rw [hq] at hr
      cases hr
      exact ⟨n, rfl, revPtr6_hex n _⟩
  · simp only [reversePointer, h128, ↓reduceIte, net_explode ip p scope hip] at he
    rcases v6ParseRefusals_proven.1 (ipv6Str ip scope) with ⟨n, hn⟩ | ⟨m, hm⟩
    · rw [hn] at he; cases he
    · rw [hm] at he; cases he; exact ⟨m, rfl⟩

set_option maxRecDepth 20000 in
/-- `IPv6Network('::%e/64').reverse_pointer` raises (`AddressValueError`, at the re-parse of
`'::%e'`). -/
theorem reversePointer_scoped_net : (reversePointer 128 .network 0 64 (some ['e'])).toBool = false := by
  decide

end PyLean.Ipaddress
