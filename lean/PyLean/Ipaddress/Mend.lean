import PyLean.Ipaddress.Compare
import PyLean.Ipaddress.FactoryTop
import PyLean.Ipaddress.FormatProps

/-!
`_BaseNetwork.__lt__`, `__eq__`, `compare_networks`, `_BaseAddress.__format__` and `ip_address` of
Lib/ipaddress.py (CPython 3.15.2), with the order of networks, the format specs that are read and the
exceptions that are caught written out instead of named by the model's own helpers.
-/

namespace PyLean.Ipaddress.Mend

open PyLean PyLean.Ipaddress

/-! ## The order of networks -/

/-- `self.network_address == other.network_address` for networks of one version: the address, and for
IPv6 the scope id. -/
def SameAddr (s n : Net) : Prop := s.addr = n.addr ∧ (versionOf s.bits = 6 → s.scope = n.scope)

instance (s n : Net) : Decidable (SameAddr s n) := by unfold SameAddr; infer_instance

/-- The three comparisons of a network `s` with each kind of operand. -/
def NetOrderOf (lt eq : Net → Operand → Py (Option Bool)) (cmp : Net → Operand → Py Int) : Prop :=
  ∀ s : Net,
    -- a network of the same version: first the address, then the netmask
    (∀ n : Net, versionOf s.bits = versionOf n.bits →
      (s.addr < n.addr →
        lt s (.net n) = .ok (some true) ∧ eq s (.net n) = .ok (some false) ∧ cmp s (.net n) = .ok (-1)) ∧
      (n.addr < s.addr →
        lt s (.net n) = .ok (some false) ∧ eq s (.net n) = .ok (some false) ∧ cmp s (.net n) = .ok 1) ∧
      (s.addr = n.addr → ¬ SameAddr s n →
        lt s (.net n) = .ok (some false) ∧ eq s (.net n) = .ok (some false) ∧ cmp s (.net n) = .ok 1) ∧
      (SameAddr s n → s.netmask < n.netmask →
        lt s (.net n) = .ok (some true) ∧ eq s (.net n) = .ok (some false) ∧ cmp s (.net n) = .ok (-1)) ∧
      (SameAddr s n → n.netmask < s.netmask →
        lt s (.net n) = .ok (some false) ∧ eq s (.net n) = .ok (some false) ∧ cmp s (.net n) = .ok 1) ∧
      (SameAddr s n → s.netmask = n.netmask →
        lt s (.net n) = .ok (some false) ∧ eq s (.net n) = .ok (some true) ∧ cmp s (.net n) = .ok 0)) ∧
    -- a network of the other version
    (∀ n : Net, versionOf s.bits ≠ versionOf n.bits →
      lt s (.net n) = .error (.typeError "~are not of the same version") ∧
      eq s (.net n) = .ok (some false) ∧
      cmp s (.net n) = .error (.typeError "~are not of the same type")) ∧
    -- an address or an interface, of the same version and of the other
    (∀ b ip sc p, versionOf s.bits = versionOf b →
      lt s (.addr b ip sc) = .ok none ∧ lt s (.iface b ip sc p) = .ok none ∧
      eq s (.addr b ip sc) = .ok none ∧ eq s (.iface b ip sc p) = .ok none ∧
      cmp s (.addr b ip sc) = .error (.named "AttributeError"
        s!"'IPv{versionOf b}Address' object has no attribute 'network_address'") ∧
      cmp s (.iface b ip sc p) = .error (.named "AttributeError"
        s!"'IPv{versionOf b}Interface' object has no attribute 'network_address'")) ∧
    (∀ b ip sc p, versionOf s.bits ≠ versionOf b →
      lt s (.addr b ip sc) = .ok none ∧ lt s (.iface b ip sc p) = .ok none ∧
      eq s (.addr b ip sc) = .ok (some false) ∧ eq s (.iface b ip sc p) = .ok (some false) ∧
      cmp s (.addr b ip sc) = .error (.typeError "~are not of the same type") ∧
      cmp s (.iface b ip sc p) = .error (.typeError "~are not of the same type")) ∧
    -- any other object
    (∀ ty, lt s (.other ty) = .ok none ∧ eq s (.other ty) = .ok none ∧
      cmp s (.other ty) = .error (.named "AttributeError" s!"'{ty}' object has no attribute 'version'"))

def NetOrder : Prop := NetOrderOf netLtOp netEqOp compareNetworks

theorem netOrder_proven : NetOrder := by
  intro s
  refine ⟨fun n hv => ?_, fun n hv => ?_, fun b ip sc p hv => ?_, fun b ip sc p hv => ?_,
    fun ty => ⟨rfl, rfl, rfl⟩⟩
  · have hb : (versionOf s.bits == versionOf n.bits) = true := by simpa using hv
    refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_, fun h h' => ?_, fun h h' => ?_, fun h h' => ?_⟩
    · have hne : s.addr ≠ n.addr := by omega
      simp [netLtOp, netEqOp, compareNetworks, netLt, netEq, addrLt, addrEq, hv, h, hne]
    · have hne : s.addr ≠ n.addr := by omega
      have hl : ¬ s.addr < n.addr := by omega
      simp [netLtOp, netEqOp, compareNetworks, netLt, netEq, addrLt, addrEq, addrGt, hv, hl, hne]
    · have h6 : versionOf s.bits = 6 ∧ s.scope ≠ n.scope := by
        unfold SameAddr at h'
        by_cases h6 : versionOf s.bits = 6
        · exact ⟨h6, fun e => h' ⟨h, fun _ => e⟩⟩
        · exact absurd ⟨h, fun e => absurd e h6⟩ h'
      have h6' : versionOf n.bits = 6 := by omega
      simp [netLtOp, netEqOp, compareNetworks, netLt, netEq, addrLt, addrEq, addrGt, h6.1, h6.2, h6', h]
    all_goals
      obtain ⟨ha, hs⟩ := h
      have he : addrEq s.bits s.addr s.scope n.addr n.scope = true := by
        unfold addrEq
        by_cases h6 : versionOf s.bits = 6
        · simp [ha, h6, hs h6]
        · simp [ha, h6]
    · have h2 : ¬ n.netmask < s.netmask := by omega
      have h3 : s.netmask ≠ n.netmask := by omega
      simp [netLtOp, netEqOp, compareNetworks, netLt, netEq, addrGt, addrLt, ha, ha ▸ he, hv, h', h3]
    · have h2 : ¬ s.netmask < n.netmask := by omega
      have h3 : s.netmask ≠ n.netmask := by omega
      simp [netLtOp, netEqOp, compareNetworks, netLt, netEq, addrGt, he, hv, h', h2, h3]
      simp [addrLt, ha]
    · simp [netLtOp, netEqOp, compareNetworks, netLt, netEq, addrGt, he, hv, h']
      simp [addrLt, ha]
  · have hb : (versionOf s.bits == versionOf n.bits) = false := by simpa using hv
    simp [netLtOp, netEqOp, compareNetworks, netEq, hv]
  · simp [netLtOp, netEqOp, compareNetworks, hv]
  · simp [netLtOp, netEqOp, compareNetworks, hv]

/-- `10.0.0.0/8`, `10.0.0.0/16`, `11.0.0.0/8`, `::%a/8`, `::%b/8`. -/
def n8 : Net := ⟨32, 0x0a000000, 8, none⟩
def n16 : Net := ⟨32, 0x0a000000, 16, none⟩
def m8 : Net := ⟨32, 0x0b000000, 8, none⟩
def ga : Net := ⟨128, 0, 8, some "a"⟩
def gb : Net := ⟨128, 0, 8, some "b"⟩

/-- The higher address first (the review's). -/
theorem higherFirst_wrong : ¬ NetOrderOf
    (fun s o => match o with | .net n => netLtOp n (.net s) | o => netLtOp s o) netEqOp compareNetworks :=
  fun h => absurd (((h n8).1 m8 rfl).1 (by decide)).1 (by decide)
/-- The netmask ignored in `<` (the review's). -/
theorem noMask_wrong : ¬ NetOrderOf
    (fun s o => match o with | .net n => .ok (some (decide (s.addr < n.addr))) | o => netLtOp s o)
    netEqOp compareNetworks :=
  fun h => absurd (((h n8).1 n16 rfl).2.2.2.1 (by decide) (by decide +kernel)).1 (by decide)
/-- The longer prefix first. -/
theorem longerFirst_wrong : ¬ NetOrderOf
    (fun s o => match o with
      | .net n => if s.addr = n.addr then .ok (some (decide (n.prefixlen < s.prefixlen))) else netLtOp s o
      | o => netLtOp s o) netEqOp compareNetworks :=
  fun h => absurd (((h n8).1 n16 rfl).2.2.2.1 (by decide) (by decide +kernel)).1 (by decide +kernel)
/-- `==` without the netmask. -/
theorem eqNoMask_wrong : ¬ NetOrderOf netLtOp
    (fun s o => match o with
      | .net n => .ok (some (versionOf s.bits == versionOf n.bits && s.addr == n.addr)) | o => netEqOp s o)
    compareNetworks :=
  fun h => absurd (((h n8).1 n16 rfl).2.2.2.1 (by decide) (by decide +kernel)).2.1 (by decide)
/-- `==` without the scope id. -/
theorem eqNoScope_wrong : ¬ NetOrderOf netLtOp
    (fun s o => match o with
      | .net n => .ok (some (s.addr == n.addr && s.netmask == n.netmask)) | o => netEqOp s o)
    compareNetworks :=
  fun h => absurd (((h ga).1 gb rfl).2.2.1 rfl (by decide)).2.1 (by decide +kernel)
/-- `compare_networks` with the signs exchanged. -/
theorem negated_wrong : ¬ NetOrderOf netLtOp netEqOp
    (fun s o => match compareNetworks s o with | .ok r => .ok (-r) | .error e => .error e) :=
  fun h => absurd (((h n8).1 m8 rfl).1 (by decide)).2.2 (by decide)
/-- `compare_networks` that gives 0 for networks that differ in the scope id only. -/
theorem scopeZero_wrong : ¬ NetOrderOf netLtOp netEqOp
    (fun s o => match o with
      | .net n => if s.addr = n.addr ∧ s.netmask = n.netmask ∧ s.bits = n.bits then .ok 0 else compareNetworks s o
      | o => compareNetworks s o) :=
  fun h => absurd (((h ga).1 gb rfl).2.2.1 rfl (by decide)).2.2 (by decide +kernel)

/-! ## `__format__` -/

/-- A spec that is read: an optional `#`, an optional `_`, then one of `x`, `b`, `n`, `X`. -/
def specOf (alt grp : Bool) (c : Char) : List Nat :=
  (if alt then [35] else []) ++ (if grp then [95] else []) ++ [c.toNat]

/-- The four types: `x`, `b`, `n`, `X`. -/
def bases : List Char := ['x', 'b', 'n', 'X']

/-- `format(obj, fmt)` for an address or an interface, with the specs that are read written out. -/
def FormatOf (f : Operand → List Nat → Py UnicodeObj.Str) : Prop :=
  ∀ (o : Operand), IsAddrLike o → OpWf o →
    f o [] = .ok ((opText o).map Char.toNat) ∧
    (∀ fmt : List Nat, fmt.getLast? = some 115 →
      f o fmt = UnicodeObj.formatStrAdvanced ((opText o).map Char.toNat) fmt) ∧
    (∀ alt grp, ∀ c ∈ bases, f o (specOf alt grp c) = .ok (expectedFmt o.bits o.ip alt grp c)) ∧
    (∀ fmt : List Nat, (∀ c ∈ fmt, c < 0x110000 ∧ ¬(0xd800 ≤ c ∧ c < 0xe000)) → fmt ≠ [] →
      fmt.getLast? ≠ some 115 → (∀ alt grp, ∀ c ∈ bases, fmt ≠ specOf alt grp c) →
      f o fmt = .error (.typeError s!"unsupported format string passed to {tpNameOf o}.__format__"))

def Format : Prop := FormatOf addrFormat

theorem ofNat_toNat {n : Nat} (h : n < 0x110000 ∧ ¬(0xd800 ≤ n ∧ n < 0xe000)) :
    (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := by unfold Nat.isValidChar; omega
  simp [Char.ofNat, hv, Char.toNat, Char.ofNatAux]

theorem fmtMatch_form {l : List Char} {a g : Bool} {c : Char} (h : fmtMatch l = some (a, g, c)) :
    c ∈ bases ∧ l.map Char.toNat = specOf a g c := by
  have hb : ∀ x, isFmtBase x = true → x ∈ bases := by
    intro x hx
    simp only [isFmtBase, Bool.or_eq_true, beq_iff_eq] at hx
    simp only [bases, List.mem_cons, List.not_mem_nil, or_false]
    rcases hx with ((h | h) | h) | h <;> simp [h]
  unfold fmtMatch at h
  split at h <;> (try split at h) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hb _ (by assumption), rfl⟩

theorem format_proven : Format := by
  intro o ho hwf
  have H := fun fmt => addrFormatSpec_proven o fmt ho hwf
  refine ⟨(H []).1 rfl, fun fmt h => (H fmt).2.1 h, ?_, ?_⟩
  · intro alt grp c hc
    refine (H _).2.2.1 alt grp c ?_
    simp only [bases, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> cases alt <;> cases grp <;> decide
  · intro fmt hcp hne h115 hno
    refine (H fmt).2.2.2 hne h115 ?_
    cases hm : fmtMatch (fmt.map Char.ofNat) with
    | none => rfl
    | some r =>
      obtain ⟨a, g, c⟩ := r
      obtain ⟨h1, h2⟩ := fmtMatch_form hm
      refine absurd ?_ (hno a g c h1)
      rw [← h2, List.map_map]
      conv => lhs; rw [← List.map_id fmt]
      exact List.map_congr_left fun x hx => (ofNat_toNat (hcp x hx)).symm

/-- `IPv4Address('10.0.0.0')`. -/
def ten : Operand := .addr 32 0x0a000000 none
theorem ten_wf : OpWf ten := by refine ⟨.inl rfl, by decide, ?_⟩; simp

/-- Never matching: always `TypeError` (the review's). -/
theorem neverMatch_wrong : ¬ FormatOf (fun o fmt =>
    if fmt.isEmpty || fmt.getLast? == some 115 then addrFormat o fmt
    else .error (.typeError s!"unsupported format string passed to {tpNameOf o}.__format__")) :=
  fun h => absurd ((h ten trivial ten_wf).2.2.1 false false 'x' (by decide)) (by decide +kernel)
/-- `X` not read. -/
theorem noUpper_wrong : ¬ FormatOf (fun o fmt =>
    if fmt.getLast? = some 88 then .error (.typeError s!"unsupported format string passed to {tpNameOf o}.__format__")
    else addrFormat o fmt) :=
  fun h => absurd ((h ten trivial ten_wf).2.2.1 false false 'X' (by decide)) (by decide +kernel)
/-- The `#` dropped. -/
theorem noAlt_wrong : ¬ FormatOf (fun o fmt => addrFormat o (fmt.filter (· ≠ 35))) :=
  fun h => absurd ((h ten trivial ten_wf).2.2.1 true false 'x' (by decide)) (by decide +kernel)
/-- `search` or `match` instead of `fullmatch`: `'xx'` is read. -/
theorem notFull_wrong : ¬ FormatOf (fun o fmt =>
    if fmt = [120, 120] then addrFormat o [120] else addrFormat o fmt) :=
  fun h => absurd ((h ten trivial ten_wf).2.2.2 [120, 120] (by decide) (by decide) (by decide) (by decide))
    (by decide +kernel)
/-- The two flags in either order: `'_#x'` is read. -/
theorem eitherOrder_wrong : ¬ FormatOf (fun o fmt =>
    if fmt = [95, 35, 120] then addrFormat o [35, 95, 120] else addrFormat o fmt) :=
  fun h => absurd ((h ten trivial ten_wf).2.2.2 [95, 35, 120] (by decide) (by decide) (by decide) (by decide))
    (by decide +kernel)
/-- `d` read as well, as for an int. -/
theorem decimal_wrong : ¬ FormatOf (fun o fmt =>
    if fmt = [100] then .ok (toString o.ip |>.toList.map Char.toNat) else addrFormat o fmt) :=
  fun h => absurd ((h ten trivial ten_wf).2.2.2 [100] (by decide) (by decide) (by decide) (by decide))
    (by decide +kernel)

/-! ## `ip_address` -/

/-- An `AddressValueError` or a `NetmaskValueError`. -/
def Caught (e : PyExc) : Prop := ∃ m, e = .named "AddressValueError" m ∨ e = .named "NetmaskValueError" m

/-- The result `(max_prefixlen, _ip, _scope_id)` of `IPv4Address(a)` and of `IPv6Address(a)`. -/
def v4Of (a : AObj) : Py (Nat × Nat × Option (List Char)) := (addrInit 32 a).map fun r => (32, r.1, r.2)
def v6Of (a : AObj) : Py (Nat × Nat × Option (List Char)) := (addrInit 128 a).map fun r => (128, r.1, r.2)

/-- `ip_address(a)` for every argument: the IPv4 address if there is one; only an
`AddressValueError` or `NetmaskValueError` of it leads on to IPv6, of which the same is true; then
`ValueError` with `repr(a)`, or what `repr(a)` raises. -/
def IpAddressOf (f : AObj → Py (Nat × Nat × Option (List Char))) : Prop :=
  ∀ a : AObj,
    (∀ r, v4Of a = .ok r → f a = .ok r) ∧
    (∀ e, v4Of a = .error e → ¬ Caught e → f a = .error e) ∧
    (∀ e, v4Of a = .error e → Caught e →
      (∀ r, v6Of a = .ok r → f a = .ok r) ∧
      (∀ e', v6Of a = .error e' → ¬ Caught e' → f a = .error e') ∧
      (∀ e', v6Of a = .error e' → Caught e' →
        (∀ x, reprAObj a = .error x → f a = .error x) ∧
        (∀ r, reprAObj a = .ok (some r) →
          f a = .error (.valueError (r ++ " does not appear to be an IPv4 or IPv6 address"))) ∧
        (reprAObj a = .ok none →
          f a = .error (.valueError "~does not appear to be an IPv4 or IPv6 address"))))

def IpAddress : Prop := IpAddressOf ipAddress

theorem caught_iff (e : PyExc) : factoryCatches e = true ↔ Caught e := by
  constructor
  · intro h
    unfold factoryCatches at h
    split at h
    · exact ⟨_, .inl rfl⟩
    · exact ⟨_, .inr rfl⟩
    · simp at h
  · rintro ⟨m, rfl | rfl⟩ <;> rfl

theorem ipAddress_eq (a : AObj) : ipAddress a = tryBoth (v4Of a) (v6Of a) (reprAObj a) "address" := rfl

theorem ipAddress_proven : IpAddress := by
  intro a
  rw [ipAddress_eq]
  refine ⟨fun r h => by simp [tryBoth, h], fun e h hc => ?_, fun e h hc => ?_⟩
  · have : factoryCatches e = false := by
      cases hf : factoryCatches e with
      | false => rfl
      | true => exact absurd ((caught_iff e).1 hf) hc
    simp [tryBoth, h, this]
  · have hf := (caught_iff e).2 hc
    refine ⟨fun r h' => by simp [tryBoth, h, hf, h'], fun e' h' hc' => ?_, fun e' h' hc' => ?_⟩
    · have : factoryCatches e' = false := by
        cases hf : factoryCatches e' with
        | false => rfl
        | true => exact absurd ((caught_iff e').1 hf) hc'
      simp [tryBoth, h, hf, h', this]
    · have hf' := (caught_iff e').2 hc'
      refine ⟨fun x hx => ?_, fun r hr => ?_, fun hr => ?_⟩
      · simp [tryBoth, h, hf, h', hf', hx, bind, Except.bind]
      · simp [tryBoth, h, hf, h', hf', hr, bind, Except.bind, notAppear]
      · simp [tryBoth, h, hf, h', hf', hr, bind, Except.bind, notAppear]

/-- An object whose `str()` raises `KeyError`. -/
def bad : AObj := .obj (.error (.keyError "k"))
/-- Every exception caught (the review's). -/
theorem catchAll_wrong : ¬ IpAddressOf (fun a => match v4Of a with
    | .ok r => .ok r
    | .error _ => match v6Of a with
      | .ok r => .ok r
      | .error _ => (reprAObj a).bind fun r => notAppear r "address") :=
  fun h => absurd ((h bad).2.1 (.keyError "k") rfl (by rintro ⟨m, h | h⟩ <;> cases h)) (by decide)
/-- Nothing caught: an IPv6 text raises what `IPv4Address` raises. -/
theorem catchNone_wrong : ¬ IpAddressOf v4Of :=
  fun h => absurd (((h (.int (2 ^ 40))).2.2 _ rfl ((caught_iff _).1 rfl)).1 (128, 2 ^ 40, none) (by decide +kernel))
    (by decide +kernel)
/-- IPv6 first. -/
theorem v6First_wrong : ¬ IpAddressOf (fun a => tryBoth (v6Of a) (v4Of a) (reprAObj a) "address") :=
  fun h => absurd ((h (.int 1)).1 (32, 1, none) (by decide +kernel)) (by decide +kernel)
/-- The text of `ip_network`. -/
theorem otherText_wrong : ¬ IpAddressOf (fun a => tryBoth (v4Of a) (v6Of a) (reprAObj a) "network") :=
  fun h => absurd ((((h (.bytes [])).2.2 _ rfl ((caught_iff _).1 (by decide +kernel))).2.2 _ rfl
    ((caught_iff _).1 (by decide +kernel))).2.1 "b''" (by decide +kernel)) (by decide +kernel)

end PyLean.Ipaddress.Mend
