import PyLean.Ipaddress.Parse4

/-! The IPv4 text format is a bijection: `IPv4Address(s)` accepts exactly the strings
`str(IPv4Address(n))`, and gives `n` back. -/

namespace PyLean.Ipaddress

open PyLean

/-- For every int `n` in `[0, 2**32)`, `IPv4Address(str(IPv4Address(n)))` stores `n`: the documented
`IPv4Address(int(IPv4Address('192.0.2.1'))) == IPv4Address('192.0.2.1')`, from the other side. -/
def V4RoundTrip : Prop :=
  ∀ n : Nat, n < 2 ^ 32 → ipv4Init (.str (ipv4Str n)) = .ok n

/-- For every string `s`, if `IPv4Address(s)` succeeds with `n` then `s` is exactly `str` of that
address: the parser accepts no second spelling (no leading zeros, signs, spaces or non-ASCII
digits), as the comment at ipaddress.py:1229-1230 ("as strict as glibc's inet_pton()") intends. -/
def V4Canonical : Prop :=
  ∀ (s : List Char) (n : Nat), ipv4Init (.str s) = .ok n → n < 2 ^ 32 ∧ ipv4Str n = s

/-! ## Octets, by evaluation -/

def dc (k : Nat) : Char := Char.ofNat (48 + k)

def okEq (r : Except OctetErr Nat) (d : Nat) : Bool :=
  match r with | .ok v => v == d | .error _ => false

/-- A character of a dotted quad: a digit or the dot. -/
def quadC (c : Char) : Bool := isDigitC c || c == '.'

def reprB (d : Nat) : Bool :=
  okEq (parseOctet (toString d).toList) d && (toString d).toList.all isDigitC &&
    !(toString d).toList.isEmpty

set_option maxRecDepth 20000 in
theorem reprB_all : ∀ d, d < 256 → reprB d = true := by decide

theorem octet_repr (d : Nat) (h : d < 256) :
    parseOctet (toString d).toList = .ok d ∧ (toString d).toList.all isDigitC = true ∧
      (toString d).toList ≠ [] := by
  have := reprB_all d h
  simp only [reprB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨?_, h2, h3⟩
  unfold okEq at h1
  split at h1
  · rename_i v hv; simp at h1; rw [hv, h1]
  · simp at h1

theorem nodot_of_digits (p : List Char) (h : p.all isDigitC = true) : '.' ∉ p := by
  intro m
  have := List.all_eq_true.mp h '.' m
  revert this; decide

def canonB (s : List Char) : Bool :=
  match parseOctet s with
  | .ok v => decide (v < 256) && (toString v).toList == s
  | .error _ => true

set_option maxRecDepth 20000 in
theorem canon1 : ∀ a, a < 10 → canonB [dc a] = true := by decide
set_option maxRecDepth 20000 in
theorem canon2 : ∀ a, a < 10 → ∀ b, b < 10 → canonB [dc a, dc b] = true := by decide
set_option maxRecDepth 20000 in
theorem canon3 : ∀ a, a < 10 → ∀ b, b < 10 → ∀ c, c < 10 → canonB [dc a, dc b, dc c] = true := by
  decide

theorem digit_dc (c : Char) (h : isDigitC c = true) : c = dc (c.toNat - 48) ∧ c.toNat - 48 < 10 := by
  simp only [isDigitC, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, by omega⟩
  unfold dc
  rw [show 48 + (c.toNat - 48) = c.toNat by omega, Char.ofNat_toNat]

theorem canonB_all (s : List Char) : canonB s = true := by
  by_cases hd : s.all isDigitC = true
  · match s, hd with
    | [], _ => decide
    | [a], hd =>
      have ha := digit_dc a (by simpa using hd)
      rw [ha.1]; exact canon1 _ ha.2
    | [a, b], hd =>
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hd
      have ha := digit_dc a hd.1
      have hb := digit_dc b hd.2
      rw [ha.1, hb.1]; exact canon2 _ ha.2 _ hb.2
    | [a, b, c], hd =>
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hd
      have ha := digit_dc a hd.1
      have hb := digit_dc b hd.2.1
      have hc := digit_dc c hd.2.2
      rw [ha.1, hb.1, hc.1]; exact canon3 _ ha.2 _ hb.2 _ hc.2
    | a :: b :: c :: d :: rest, hd =>
      have hl : (a :: b :: c :: d :: rest).length > 3 := by simp
      simp [canonB, parseOctet, hd, hl]
  · cases s with
    | nil => decide
    | cons x xs => simp [canonB, parseOctet, hd]

theorem octet_canon (s : List Char) (v : Nat) (h : parseOctet s = .ok v) :
    v < 256 ∧ (toString v).toList = s := by
  have := canonB_all s
  simp only [canonB, h, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this

/-! ## Splitting and joining -/

theorem split_ne_nil (sep : Char) (s : List Char) : splitOn1 sep s ≠ [] := by
  cases s with
  | nil => simp [splitOn1]
  | cons c cs =>
    unfold splitOn1
    split
    · simp
    · split <;> simp

theorem join_cons_cons (sep c : Char) (p : List Char) (ps : List (List Char)) :
    joinOn1 sep ((c :: p) :: ps) = c :: joinOn1 sep (p :: ps) := by
  cases ps <;> simp [joinOn1]

theorem join_split (sep : Char) (s : List Char) : joinOn1 sep (splitOn1 sep s) = s := by
  induction s with
  | nil => simp [splitOn1, joinOn1]
  | cons c cs ih =>
    unfold splitOn1
    by_cases hc : c = sep
    · subst hc
      simp only [if_true]
      cases hsp : splitOn1 c cs with
      | nil => exact absurd hsp (split_ne_nil c cs)
      | cons p ps => rw [hsp] at ih; simp [joinOn1, ih]
    · simp only [hc, if_false]
      cases hsp : splitOn1 sep cs with
      | nil => exact absurd hsp (split_ne_nil sep cs)
      | cons p ps => rw [hsp] at ih; simp only; rw [join_cons_cons, ih]

theorem split_nosep (sep : Char) (p : List Char) (h : sep ∉ p) : splitOn1 sep p = [p] := by
  induction p with
  | nil => simp [splitOn1]
  | cons c cs ih =>
    have hc : c ≠ sep := by intro e; subst e; simp at h
    have h' : sep ∉ cs := by intro m; exact h (by simp [m])
    simp [splitOn1, hc, ih h']

theorem split_append (sep : Char) (p t : List Char) (h : sep ∉ p) :
    splitOn1 sep (p ++ sep :: t) = p :: splitOn1 sep t := by
  induction p with
  | nil => simp [splitOn1]
  | cons c cs ih =>
    have hc : c ≠ sep := by intro e; subst e; simp at h
    have h' : sep ∉ cs := by intro m; exact h (by simp [m])
    simp [splitOn1, hc, ih h']

theorem split_join (sep : Char) (parts : List (List Char)) (hne : parts ≠ [])
    (h : ∀ p ∈ parts, sep ∉ p) : splitOn1 sep (joinOn1 sep parts) = parts := by
  induction parts with
  | nil => exact absurd rfl hne
  | cons p ps ih =>
    cases ps with
    | nil => simp [joinOn1, split_nosep sep p (h p (by simp))]
    | cons q qs =>
      simp only [joinOn1]
      rw [split_append sep p _ (h p (by simp)), ih (by simp) (fun r hr => h r (by simp [hr]))]

/-! ## Bytes -/

theorem from_to_bytes (n : Nat) (h : n < 2 ^ 32) : fromBytesBig (toBytes4 n) = n := by
  simp [fromBytesBig, toBytes4]; omega

theorem to_from_bytes (a b c d : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    toBytes4 (fromBytesBig [a, b, c, d]) = [a, b, c, d] ∧ fromBytesBig [a, b, c, d] < 2 ^ 32 := by
  simp [fromBytesBig, toBytes4]; omega

/-! ## The two directions -/

theorem all_join (f : Char → Bool) (sep : Char) (parts : List (List Char)) (hs : f sep = true)
    (h : ∀ p ∈ parts, p.all f = true) : (joinOn1 sep parts).all f = true := by
  induction parts with
  | nil => simp [joinOn1]
  | cons p ps ih =>
    cases ps with
    | nil => simpa [joinOn1] using h p (by simp)
    | cons q qs =>
      simp only [joinOn1, List.all_append, List.all_cons, Bool.and_eq_true]
      exact ⟨h p (by simp), hs, ih (fun r hr => h r (by simp [hr]))⟩

theorem digits_quad (p : List Char) (h : p.all isDigitC = true) : p.all quadC = true := by
  simp only [List.all_eq_true] at h ⊢
  intro c hc; simp [quadC, h c hc]

/-- `_BaseV4._ip_int_from_string` reads `_string_from_ip_int` of every 32-bit int back, and that
text holds no `/`. -/
theorem ipIntFromString4_roundtrip (n : Nat) (hn : n < 2 ^ 32) :
    ipIntFromString4 (stringFromIpInt4 n) = .ok n ∧ '/' ∉ stringFromIpInt4 n := by
  obtain ⟨p1, d1, e1⟩ := octet_repr (n / 2 ^ 24 % 256) (Nat.mod_lt _ (by decide))
  obtain ⟨p2, d2, e2⟩ := octet_repr (n / 2 ^ 16 % 256) (Nat.mod_lt _ (by decide))
  obtain ⟨p3, d3, e3⟩ := octet_repr (n / 2 ^ 8 % 256) (Nat.mod_lt _ (by decide))
  obtain ⟨p4, d4, e4⟩ := octet_repr (n % 256) (Nat.mod_lt _ (by decide))
  have hsplit := split_join '.' [(toString (n / 2 ^ 24 % 256)).toList, (toString (n / 2 ^ 16 % 256)).toList,
      (toString (n / 2 ^ 8 % 256)).toList, (toString (n % 256)).toList] (by simp)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl)
      · exact nodot_of_digits _ d1
      · exact nodot_of_digits _ d2
      · exact nodot_of_digits _ d3
      · exact nodot_of_digits _ d4)
  have hall := all_join quadC '.' [(toString (n / 2 ^ 24 % 256)).toList, (toString (n / 2 ^ 16 % 256)).toList,
      (toString (n / 2 ^ 8 % 256)).toList, (toString (n % 256)).toList] (by decide)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl)
      · exact digits_quad _ d1
      · exact digits_quad _ d2
      · exact digits_quad _ d3
      · exact digits_quad _ d4)
  have hslash : '/' ∉ joinOn1 '.' [(toString (n / 2 ^ 24 % 256)).toList, (toString (n / 2 ^ 16 % 256)).toList,
      (toString (n / 2 ^ 8 % 256)).toList, (toString (n % 256)).toList] := by
    intro m
    have := List.all_eq_true.mp hall '/' m
    revert this; decide
  have hne : (joinOn1 '.' [(toString (n / 2 ^ 24 % 256)).toList, (toString (n / 2 ^ 16 % 256)).toList,
      (toString (n / 2 ^ 8 % 256)).toList, (toString (n % 256)).toList]).isEmpty = false := by
    simp [joinOn1]
  have hb := from_to_bytes n hn
  simp only [toBytes4] at hb
  simp only [stringFromIpInt4, toBytes4, List.map_cons, List.map_nil]
  refine ⟨?_, hslash⟩
  unfold ipIntFromString4
  rw [if_neg (by simp only [hne]; decide), hsplit]
  simp only [parseOctets, p1, p2, p3, p4, Except.map]
  simp [hb]

/-- Every string `_BaseV4._ip_int_from_string` accepts is `_string_from_ip_int` of its value. -/
theorem ipIntFromString4_canonical (s : List Char) (n : Nat) (h : ipIntFromString4 s = .ok n) :
    n < 2 ^ 32 ∧ stringFromIpInt4 n = s := by
  unfold ipIntFromString4 at h
  split at h
  · simp at h
  · dsimp only at h
    split at h
    · simp at h
    · rename_i hlen
      split at h
      · rename_i bs hbs
        simp only [Except.ok.injEq] at h
        subst h
        have hjs := join_split '.' s
        generalize splitOn1 '.' s = parts at hbs hlen hjs
        match parts, hlen, hbs, hjs with
        | [o1, o2, o3, o4], _, hbs, hjs =>
          cases e1 : parseOctet o1 <;> simp [parseOctets, e1, Except.map] at hbs
          rename_i b1
          cases e2 : parseOctet o2 <;> simp [e2] at hbs
          rename_i b2
          cases e3 : parseOctet o3 <;> simp [e3] at hbs
          rename_i b3
          cases e4 : parseOctet o4 <;> simp [e4] at hbs
          rename_i b4
          subst hbs
          obtain ⟨l1, r1⟩ := octet_canon o1 b1 e1
          obtain ⟨l2, r2⟩ := octet_canon o2 b2 e2
          obtain ⟨l3, r3⟩ := octet_canon o3 b3 e3
          obtain ⟨l4, r4⟩ := octet_canon o4 b4 e4
          obtain ⟨tb, lt⟩ := to_from_bytes b1 b2 b3 b4 l1 l2 l3 l4
          refine ⟨lt, ?_⟩
          simp only [stringFromIpInt4, tb, List.map_cons, List.map_nil, r1, r2, r3, r4]
          exact hjs
        | [], h, _, _ | [_], h, _, _ | [_, _], h, _, _ | [_, _, _], h, _, _ => simp at h
        | _ :: _ :: _ :: _ :: _ :: _, h, _, _ => simp at h
      · simp at h

theorem v4RoundTrip_proven : V4RoundTrip := by
  intro n hn
  obtain ⟨h1, h2⟩ := ipIntFromString4_roundtrip n hn
  simp [ipv4Init, ipv4Str, h2, h1]

theorem v4Canonical_proven : V4Canonical := by
  intro s n h
  simp only [ipv4Init] at h
  split at h
  · simp at h
  · exact ipIntFromString4_canonical s n h

/-- `IPv4Address(int)` and `IPv4Address(bytes)`, ipaddress.py:1286-1296, with `_check_int_address`
(:407-414) and `_check_packed_address(address, 4)` (:416-421): an int is stored exactly when it is
in `[0, 2**32)`, and otherwise `AddressValueError` names it and the bound; four big-endian bytes
`ip.to_bytes(4, 'big')` give `ip` back, and any other length raises `AddressValueError` with the
bytes' repr and both lengths. The class matters: `ip_address` catches `AddressValueError` and
`NetmaskValueError` only (:41-49). So does the one exception: an out-of-range int of more than 4300
digits (`10 ** 4300 ≤ |v|`) cannot be formatted with `%d` for the message, and raises the plain
`ValueError` of the int/str digit limit (`Objects/longobject.c:2207-2216`), which `ip_address` lets
through. -/
def V4InitIntBytes : Prop :=
  (∀ v : Int, ipv4Init (.int v) =
    if v < 0 ∨ 2 ^ 32 ≤ v then
      (if 10 ^ 4300 ≤ v.natAbs then .error (.valueError intStrLimitMsg)
      else if v < 0 then
        .error (.named "AddressValueError" s!"{v} (< 0) is not permitted as an IPv{(4 : Nat)} address")
      else
        .error (.named "AddressValueError"
          s!"{v} (>= 2**{(32 : Nat)}) is not permitted as an IPv{(4 : Nat)} address"))
    else .ok v.toNat) ∧
  (∀ n : Nat, n < 2 ^ 32 → ipv4Init (.bytes (toBytes4 n)) = .ok n) ∧
  (∀ b : List Nat, b.length ≠ 4 →
    ipv4Init (.bytes b) = .error (.named "AddressValueError"
      s!"{bytesRepr b} (len {b.length} != {(4 : Nat)}) is not permitted as an IPv{(4 : Nat)} address"))

theorem v4InitIntBytes_proven : V4InitIntBytes := by
  refine ⟨fun v => ?_, fun n hn => ?_, fun b hb => ?_⟩
  · have hA : ((allOnes 32 : Nat) : Int) = 4294967295 := by simp [allOnes]
    have hv : versionOf 32 = 4 := rfl
    simp only [ipv4Init, checkIntAddress, fmtIntD, hA, hv]
    cases hT : intStrTooLong v
    · have hb : ¬ 10 ^ 4300 ≤ v.natAbs := fun h => by simp [(intStrTooLong_iff v).2 h] at hT
      by_cases h0 : v < 0
      · simp [h0, hb, bind, Except.bind, toStr_str]
      · by_cases h1 : v > 4294967295
        · have h1' : (4294967296 : Int) ≤ v := by omega
          simp [h0, h1, h1', hb, bind, Except.bind, toStr_str]
        · have h1' : ¬ ((2 : Int) ^ 32 ≤ v) := by omega
          simp [h0, h1, h1'] <;> omega
    · have hb : 10 ^ 4300 ≤ v.natAbs := (intStrTooLong_iff v).1 hT
      by_cases h0 : v < 0
      · simp [h0, hb, bind, Except.bind, toStr_str]
      · have h1 : v > 4294967295 := by have := ge_pow128_of_tooLong hb h0; omega
        have h1' : (4294967296 : Int) ≤ v := by omega
        simp [h0, h1, h1', hb, bind, Except.bind, toStr_str] <;> omega
  · have := from_to_bytes n hn
    simp only [ipv4Init, checkPackedAddress, toBytes4, List.length_cons, List.length_nil] at this ⊢
    simp [this, bind, Except.bind, pure, Except.pure]
  · simp [ipv4Init, checkPackedAddress, hb, versionOf, bind, Except.bind]

/-- `_BaseV4._parse_octet`, ipaddress.py:1206-1239, by input: the empty string, a string with a
character other than an ASCII digit, more than three digits, a leading zero, and a value above 255
raise the five `ValueError`s in that order of precedence (`octetMsg` holds their messages, :1220,
:1223-1224, :1228-1229, :1233-1234, :1238); every other string is its decimal value. -/
def ParseOctetSpec : Prop :=
  ∀ s : List Char,
    (s = [] → parseOctet s = .error .empty) ∧
    (s ≠ [] → s.all isDigitC = false → parseOctet s = .error .nonDigit) ∧
    (s.all isDigitC = true → 3 < s.length → parseOctet s = .error .tooLong) ∧
    (s.all isDigitC = true → 2 ≤ s.length → s.length ≤ 3 → s.head? = some '0' →
      parseOctet s = .error .leadingZero) ∧
    (s.all isDigitC = true → 1 ≤ s.length → s.length ≤ 3 → (s.length = 1 ∨ s.head? ≠ some '0') →
      parseOctet s = if digitsVal s ≤ 255 then .ok (digitsVal s) else .error (.tooBig (digitsVal s)))

theorem parseOctetSpec_proven : ParseOctetSpec := by
  intro s
  refine ⟨fun h => by simp [h, parseOctet], fun h hd => ?_, fun hd hl => ?_, fun hd h2 h3 hz => ?_,
    fun hd h1 h3 hz => ?_⟩
  · have : s.isEmpty = false := by cases s <;> simp_all
    simp [parseOctet, this, hd]
  · have : s.isEmpty = false := by cases s <;> simp_all
    simp [parseOctet, this, hd, hl]
  · have : s.isEmpty = false := by cases s <;> simp_all
    have hne : s ≠ ['0'] := by intro e; subst e; simp at h2
    have : ¬ s.length > 3 := by omega
    simp [parseOctet, *]
  · have he : s.isEmpty = false := by cases s <;> simp_all
    have hl : ¬ s.length > 3 := by omega
    have hz' : ¬ (s ≠ ['0'] ∧ s.head? = some '0') := by
      rintro ⟨h1, h2⟩
      rcases hz with hz | hz
      · match s, hz, h1, h2 with
        | [c], _, h1, h2 => simp at h2; exact h1 (by rw [h2])
      · exact hz h2
    simp only [parseOctet, he, hd, hl, hz', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hv : digitsVal s ≤ 255
    · simp [hv]
    · simp [hv]

theorem parseOctets_first (pre post : List (List Char)) (o : List Char) (e : OctetErr)
    (hpre : ∀ p ∈ pre, ∃ v, parseOctet p = .ok v) (ho : parseOctet o = .error e) :
    parseOctets (pre ++ o :: post) = .error (o, e) := by
  induction pre with
  | nil => simp [parseOctets, ho]
  | cons p ps ih =>
    obtain ⟨v, hv⟩ := hpre p (by simp)
    simp [parseOctets, hv, ih (fun q hq => hpre q (by simp [hq])), Except.map]

/-- `IPv4Address(s)` for a str `s`, ipaddress.py:1298-1302 and `_ip_int_from_string` (:1180-1203):
it stores an int or raises `AddressValueError`, never another class (`ip_address` relies on that
to fall through to IPv6, :41-49, and `_prefix_from_ip_string` to report a bad mask, :506-508), and
the message is that of the first check that fails: a `/` (:1300-1301), the empty string
(:1193-1194), other than four dot-separated parts (:1196-1198), then the first octet `_parse_octet`
refuses, as `'<octet message> in <repr>'` (:1200-1203). `reprPlain` is `repr(s)` where the model renders it. -/
def V4StrRefusals : Prop :=
  (∀ s, (∃ n, ipv4Init (.str s) = .ok n) ∨ ∃ m, ipv4Init (.str s) = .error (.named "AddressValueError" m)) ∧
  (∀ s, '/' ∈ s → ipv4Init (.str s) = .error (avErr ((reprPlain s).map ("Unexpected '/' in " ++ ·)))) ∧
  ipv4Init (.str []) = .error (.named "AddressValueError" "Address cannot be empty") ∧
  (∀ s, s ≠ [] → '/' ∉ s → (splitOn1 '.' s).length ≠ 4 →
    ipv4Init (.str s) = .error (avErr ((reprPlain s).map ("Expected 4 octets in " ++ ·)))) ∧
  (∀ s pre o post e, '/' ∉ s → splitOn1 '.' s = pre ++ o :: post → pre.length + post.length = 3 →
    (∀ p ∈ pre, ∃ v, parseOctet p = .ok v) → parseOctet o = .error e →
    ipv4Init (.str s) = .error (avErr (do let m ← octetMsg o e; let r ← reprPlain s; pure (m ++ " in " ++ r))))

theorem v4StrRefusals_proven : V4StrRefusals := by
  refine ⟨fun s => ?_, fun s h => ?_, ?_, fun s hne hs hl => ?_, fun s pre o post e hs hsp hlen hpre ho => ?_⟩
  · unfold ipv4Init ipIntFromString4 avErr
    dsimp only
    split
    · exact Or.inr ⟨_, rfl⟩
    · split
      · exact Or.inr ⟨_, rfl⟩
      · split
        · exact Or.inr ⟨_, rfl⟩
        · split
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inr ⟨_, rfl⟩
  · simp [ipv4Init, h]
  · decide
  · have he : s.isEmpty = false := by cases s <;> simp_all
    simp [ipv4Init, hs, ipIntFromString4, he, hl]
  · have hl4 : (splitOn1 '.' s).length = 4 := by rw [hsp]; simp; omega
    have he : s.isEmpty = false := by
      cases s with
      | nil => simp [splitOn1] at hl4
      | cons _ _ => rfl
    have hl4' : pre.length + (post.length + 1) = 4 := by omega
    simp [ipv4Init, hs, ipIntFromString4, he, hl4', hsp, parseOctets_first pre post o e hpre ho]

/-! ## `_BaseV4._string_from_ip_int` on every int -/

theorem toBytesBE_four (n : Nat) : toBytesBE 4 n = toBytes4 n := by
  show [n / 256 ^ 3 % 256, n / 256 ^ 2 % 256, n / 256 ^ 1 % 256, n / 256 ^ 0 % 256] = _
  simp [toBytes4]

theorem e32N : (2 : Nat) ^ 32 = 4294967296 := rfl
theorem e32I : (2 : Int) ^ 32 = 4294967296 := rfl

/-- For a 32-bit int, `_string_from_ip_int` returns `stringFromIpInt4`. -/
theorem stringFromIpInt4Py_ok (n : Nat) (h : n < 2 ^ 32) :
    stringFromIpInt4Py (n : Int) = .ok (stringFromIpInt4 n) := by
  have h0 : ¬ ((n : Int) < 0) := by omega
  have h1 : ¬ (256 ^ 4 ≤ (n : Int).toNat) := by
    rw [Int.toNat_natCast]
    rw [e32N] at h
    show ¬ 4294967296 ≤ n
    omega
  rw [stringFromIpInt4Py, intToBytesPy, if_neg h0, toBytesPy, if_neg h1, Int.toNat_natCast,
    toBytesBE_four]
  rfl

/-- `_BaseV4._string_from_ip_int(ip_int)`, ipaddress.py:1242-1252, for every int: `ip_int.to_bytes(4,
'big')` (:1252) raises `OverflowError("can't convert negative int to unsigned")` for a negative int
and `OverflowError('int too big to convert')` for one of 2**32 or more (Objects/longobject.c:1127-1133,
:1248-1252); for every other int it returns the one string that `_ip_int_from_string` reads back as
that int, and nothing else. So a version that wrapped mod 2**32 (`2**32` as `'0.0.0.0'`), raised in
range, or printed another spelling (leading zeros, another order) fails this. -/
def StringFromIpInt4Spec : Prop :=
  (∀ n : Int, n < 0 →
    stringFromIpInt4Py n = .error (.overflowError "can't convert negative int to unsigned")) ∧
  (∀ n : Int, 2 ^ 32 ≤ n → stringFromIpInt4Py n = .error (.overflowError "int too big to convert")) ∧
  (∀ (n : Int) (s : List Char),
    stringFromIpInt4Py n = .ok s ↔ 0 ≤ n ∧ ipIntFromString4 s = .ok n.toNat)

theorem stringFromIpInt4Spec_proven : StringFromIpInt4Spec := by
  have hneg : ∀ n : Int, n < 0 →
      stringFromIpInt4Py n = .error (.overflowError "can't convert negative int to unsigned") := by
    intro n h
    rw [stringFromIpInt4Py, intToBytesPy, if_pos h]
    rfl
  have hbig : ∀ n : Int, 2 ^ 32 ≤ n →
      stringFromIpInt4Py n = .error (.overflowError "int too big to convert") := by
    intro n h
    rw [e32I] at h
    have h0 : ¬ n < 0 := by omega
    have h1 : 256 ^ 4 ≤ n.toNat := by
      show 4294967296 ≤ n.toNat
      omega
    rw [stringFromIpInt4Py, intToBytesPy, if_neg h0, toBytesPy, if_pos h1]
    rfl
  refine ⟨hneg, hbig, fun n s => ⟨fun h => ?_, fun ⟨h0, hp⟩ => ?_⟩⟩
  · by_cases h0 : n < 0
    · rw [hneg n h0] at h; cases h
    by_cases h1 : 2 ^ 32 ≤ n
    · rw [hbig n h1] at h; cases h
    rw [e32I] at h1
    have hm : n = ((n.toNat : Nat) : Int) := by omega
    have hlt : n.toNat < 2 ^ 32 := by rw [e32N]; omega
    rw [hm, stringFromIpInt4Py_ok _ hlt] at h
    simp only [Except.ok.injEq] at h
    subst h
    exact ⟨by omega, (ipIntFromString4_roundtrip _ hlt).1⟩
  · obtain ⟨hlt, hs⟩ := ipIntFromString4_canonical s _ hp
    have hm : n = ((n.toNat : Nat) : Int) := by omega
    rw [hm, stringFromIpInt4Py_ok _ hlt, hs]

/-! ## `_BaseV4._ip_int_from_string` on every string -/

/-- `_BaseV4._ip_int_from_string(ip_str)`, ipaddress.py:1180-1203, on every str, `/` included
(`_prefix_from_ip_string` passes a mask string to it directly, :505-508, so the tuple mask
`('10.0.0.0', '255.0.0.0/8')` reaches it without `IPv4Address`'s `/` check): it accepts exactly
the strings `_string_from_ip_int` writes, each as the int written (so `'255.0.0.0/8'` and every
other string holding `/` is refused); everything else raises `AddressValueError`, never another
class (the docstring's "Raises", which `_prefix_from_ip_string` relies on to report a bad mask,
:506-508), with the message of the first failed check: empty (:1193-1194), other than four
`.`-separated parts (:1196-1198), then the first octet `_parse_octet` refuses (:1200-1203). -/
def V4IpIntFromString : Prop :=
  (∀ (s : List Char) (n : Nat), ipIntFromString4 s = .ok n ↔ stringFromIpInt4Py n = .ok s) ∧
  (∀ s, '/' ∈ s → ∃ m, ipIntFromString4 s = .error (.named "AddressValueError" m)) ∧
  (∀ s, (∃ n, ipIntFromString4 s = .ok n) ∨ ∃ m, ipIntFromString4 s = .error (.named "AddressValueError" m)) ∧
  ipIntFromString4 [] = .error (.named "AddressValueError" "Address cannot be empty") ∧
  (∀ s, s ≠ [] → (splitOn1 '.' s).length ≠ 4 →
    ipIntFromString4 s = .error (avErr ((reprPlain s).map ("Expected 4 octets in " ++ ·)))) ∧
  (∀ s pre o post e, splitOn1 '.' s = pre ++ o :: post → pre.length + post.length = 3 →
    (∀ p ∈ pre, ∃ v, parseOctet p = .ok v) → parseOctet o = .error e →
    ipIntFromString4 s = .error (avErr (do let m ← octetMsg o e; let r ← reprPlain s; pure (m ++ " in " ++ r))))

theorem v4IpIntFromString_proven : V4IpIntFromString := by
  have hiff : ∀ (s : List Char) (n : Nat), ipIntFromString4 s = .ok n ↔ stringFromIpInt4Py n = .ok s := by
    intro s n
    constructor
    · intro h
      obtain ⟨hlt, hs⟩ := ipIntFromString4_canonical s n h
      rw [stringFromIpInt4Py_ok n hlt, hs]
    · intro h
      have := (stringFromIpInt4Spec_proven.2.2 n s).mp h
      rw [Int.toNat_natCast] at this
      exact this.2
  have hcls : ∀ s, (∃ n, ipIntFromString4 s = .ok n) ∨
      ∃ m, ipIntFromString4 s = .error (.named "AddressValueError" m) := by
    intro s
    unfold ipIntFromString4 avErr
    dsimp only
    split
    · exact Or.inr ⟨_, rfl⟩
    · split
      · exact Or.inr ⟨_, rfl⟩
      · split
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
  refine ⟨hiff, fun s hs => ?_, hcls, rfl, fun s hne hl => ?_,
    fun s pre o post e hsp hlen hpre ho => ?_⟩
  · rcases hcls s with ⟨n, hn⟩ | h
    · obtain ⟨hlt, hstr⟩ := ipIntFromString4_canonical s n hn
      have := (ipIntFromString4_roundtrip n hlt).2
      rw [hstr] at this
      exact absurd hs this
    · exact h
  · have he : s.isEmpty = false := by cases s <;> simp_all
    simp [ipIntFromString4, he, hl]
  · have hl4 : (splitOn1 '.' s).length = 4 := by rw [hsp]; simp; omega
    have he : s.isEmpty = false := by
      cases s with
      | nil => simp [splitOn1] at hl4
      | cons _ _ => rfl
    have hl4' : pre.length + (post.length + 1) = 4 := by omega
    simp [ipIntFromString4, he, hl4', hsp, parseOctets_first pre post o e hpre ho]

end PyLean.Ipaddress
