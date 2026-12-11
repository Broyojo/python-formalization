import PyLean.Ipaddress.Text
import PyLean.UnicodeObj.Repr

/-!
`repr()` of addresses, interfaces and networks, CPython 3.15.2 `Lib/ipaddress.py`:
`_BaseAddress.__repr__` (:598-599), which `IPv4Address`, `IPv6Address`, `IPv4Interface` and
`IPv6Interface` inherit, and `_BaseNetwork.__repr__` (:671-672), both
`'%s(%r)' % (self.__class__.__name__, str(self))`. `%r` of the str is `unicode_repr`
(`PyLean.UnicodeObj.unicodeRepr`, Objects/unicodeobject.c:12707-12795); texts are code points.
-/

namespace PyLean.Ipaddress

open PyLean

/-- A text as code points. -/
def cps (s : List Char) : List Nat := s.map Char.toNat

/-- `'%s(%r)' % (name, s)`. -/
def reprWrap (name : String) (s : List Char) : List Nat :=
  cps name.toList ++ [40] ++ UnicodeObj.unicodeRepr (cps s) ++ [41]

/-- `repr()` of an address, `_BaseAddress.__repr__`, :598-599, for a class named `name`. -/
def addrReprPy (name : String) (bits ip : Nat) (sc : Option (List Char)) : Py (List Nat) :=
  (addrStrPy bits ip sc).map (reprWrap name)

/-- `repr()` of an interface: the inherited `_BaseAddress.__repr__` with the interface's `str()`. -/
def ifaceReprPy (name : String) (bits ip : Nat) (sc : Option (List Char)) (p : Nat) : Py (List Nat) :=
  (ifaceStrPy bits ip sc p).map (reprWrap name)

/-- `repr()` of a network, `_BaseNetwork.__repr__`, :671-672. -/
def netReprPy (name : String) (n : Net) : Py (List Nat) :=
  (netStrPy n).map (reprWrap name)

/-- A code point `repr` writes as itself inside single quotes. -/
def PlainCp (ch : Nat) : Prop := 32 ≤ ch ∧ ch < 127 ∧ ch ≠ 39 ∧ ch ≠ 92

theorem scan_plain : ∀ (l : List Nat) (a : UnicodeObj.ReprScan), (∀ ch ∈ l, PlainCp ch) → a.squote = 0 →
    (l.foldl UnicodeObj.reprScanStep a).squote = 0 ∧
      (l.foldl UnicodeObj.reprScanStep a).osize = a.osize + l.length
  | [], a, _, h => ⟨h, by simp⟩
  | ch :: l, a, hl, h => by
    obtain ⟨h1, h2, h3, h4⟩ := hl ch (by simp)
    have hl' : ∀ c ∈ l, PlainCp c := fun c hc => hl c (by simp [hc])
    have step : (UnicodeObj.reprScanStep a ch).squote = 0 ∧
        (UnicodeObj.reprScanStep a ch).osize = a.osize + 1 := by
      unfold UnicodeObj.reprScanStep
      by_cases e : ch = 34
      · simp [e, h]
      · have n1 : ¬ (ch = 92 ∨ ch = 9 ∨ ch = 13 ∨ ch = 10) := by omega
        have n2 : ¬ (ch < 32 ∨ ch = 0x7f) := by omega
        have n3 : ch < 0x7f := by omega
        simp [h3, e, n1, n2, n3, h]
    obtain ⟨ih1, ih2⟩ := scan_plain l _ hl' step.1
    refine ⟨ih1, ?_⟩
    simp only [List.foldl_cons, List.length_cons]
    rw [ih2, step.2]; omega

/-- `repr()` of a text of printable ASCII characters other than `'` and `\`: the text in single
quotes. -/
theorem unicodeRepr_plain (l : List Nat) (h : ∀ ch ∈ l, PlainCp ch) :
    UnicodeObj.unicodeRepr l = 39 :: l ++ [39] := by
  obtain ⟨h1, h2⟩ := scan_plain l {} h rfl
  simp only [UnicodeObj.unicodeRepr, UnicodeObj.unicodeReprFull, UnicodeObj.reprFinish,
    UnicodeObj.reprScan, h1, h2]
  simp [UnicodeObj.reprQuote]

theorem v6C_plain (c : Char) (h : v6C c = true) : PlainCp c.toNat := by
  have hc : c.toNat = 58 ∨ c.toNat = 46 ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102) ∨
      (65 ≤ c.toNat ∧ c.toNat ≤ 70) := by
    by_cases e1 : c = ':'
    · left; subst e1; rfl
    by_cases e2 : c = '.'
    · right; left; subst e2; rfl
    right; right
    unfold v6C isHexC at h
    simp [e1, e2] at h
    omega
  unfold PlainCp; omega

theorem digit_plain (c : Char) (h : c.isDigit = true) : PlainCp c.toNat := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a, b⟩ := h
  have a' : 48 ≤ c.toNat := a
  have b' : c.toNat ≤ 57 := b
  unfold PlainCp; omega

/-- The texts `str()` prints without a scope id are plain: hex digits, `:`, `.`, `/` and decimal
digits. -/
theorem addrText_plain (bits ip : Nat) (hb : IsVersion bits) (hip : ip < 2 ^ bits) :
    ∀ c ∈ addrText bits ip none, PlainCp c.toNat := by
  intro c hc
  apply v6C_plain
  rcases hb with rfl | rfl
  · exact List.all_eq_true.mp (v6C_of_quad _ (ipv4Str_facts ip).1) c hc
  · simp only [addrText, show ¬ ((128 : Nat) = 32) by decide, ↓reduceIte, v6Text, addScope] at hc
    by_cases hq : ip / 2 ^ 32 = 0xFFFF
    · simp only [hq, ↓reduceIte] at hc
      rcases List.mem_append.mp hc with h | h
      · have hx : ∀ x ∈ "::ffff:".toList, v6C x = true := by decide
        exact hx c h
      · exact List.all_eq_true.mp (v6C_of_quad _ (ipv4Str_facts _).1) c h
    · simp only [hq, ↓reduceIte] at hc
      exact List.all_eq_true.mp (plain_chars ip) c hc

theorem slashNum_plain (s : List Char) (p : Nat) (h : ∀ c ∈ s, PlainCp c.toNat) :
    ∀ c ∈ slashNum s p, PlainCp c.toNat := by
  intro c hc
  simp only [slashNum, List.mem_append, List.mem_cons] at hc
  rcases hc with hc | hc | hc
  · exact h c hc
  · subst hc; unfold PlainCp; decide
  · exact digit_plain c (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)

theorem reprWrap_plain (name : String) (s : List Char) (h : ∀ c ∈ s, PlainCp c.toNat) :
    reprWrap name s = cps (name.toList ++ "('".toList ++ s ++ "')".toList) := by
  have h' : ∀ ch ∈ cps s, PlainCp ch := by
    intro ch hch
    simp only [cps, List.mem_map] at hch
    obtain ⟨c, hc, rfl⟩ := hch
    exact h c hc
  simp only [reprWrap]
  rw [unicodeRepr_plain _ h']
  simp [cps]

/-- `repr()` of every address, interface and network of either version, for a class named `name`
(`self.__class__.__name__`, so a subclass prints its own name) and any scope id: exactly
`name(` + `repr(str(self))` + `)`, with `str(self)` the text `NetTextSpec`, `IfaceTextSpec` and
`V6StrForm` pin (`addrText`, then `/prefixlen` for interfaces and networks) and `repr` of a str the
`unicode_repr` model (a scope id holding `'`, `\`, control or non-ASCII characters is escaped or
switches to double quotes). Without a scope id the text is plain ASCII, so the result is
`name('text')` (docs: `IPv4Address('192.168.0.1')`). -/
def ReprSpec : Prop :=
  (∀ name bits ip sc, IsVersion bits → ip < 2 ^ bits →
    addrReprPy name bits ip sc = .ok (reprWrap name (addrText bits ip sc))) ∧
  (∀ name bits ip (sc : Option String) p, IsVersion bits → ip < 2 ^ bits → p ≤ bits →
    ifaceReprPy name bits ip (scopeChars sc) p =
      .ok (reprWrap name (slashNum (addrText bits ip (scopeChars sc)) p))) ∧
  (∀ name (n : Net), IsVersion n.bits → n.Valid →
    netReprPy name n = .ok (reprWrap name (slashNum (addrText n.bits n.addr (scopeChars n.scope)) n.prefixlen))) ∧
  (∀ name bits ip p, IsVersion bits → ip < 2 ^ bits →
    reprWrap name (addrText bits ip none) = cps (name.toList ++ "('".toList ++ addrText bits ip none ++ "')".toList) ∧
    reprWrap name (slashNum (addrText bits ip none) p) =
      cps (name.toList ++ "('".toList ++ slashNum (addrText bits ip none) p ++ "')".toList))

theorem reprSpec_proven : ReprSpec := by
  refine ⟨fun name bits ip sc hb hip => ?_, fun name bits ip sc p hb hip hp => ?_,
    fun name n hb hv => ?_, fun name bits ip p hb hip => ?_⟩
  · simp [addrReprPy, addrStrPy_text bits ip sc hb hip, Except.map]
  · simp [ifaceReprPy, (ifaceTextSpec_proven bits ip sc p hb hip hp).1, Except.map]
  · simp [netReprPy, (netTextSpec_proven n hb hv).1, Except.map]
  · have h := addrText_plain bits ip hb hip
    exact ⟨reprWrap_plain name _ h, reprWrap_plain name _ (slashNum_plain _ p h)⟩

end PyLean.Ipaddress
