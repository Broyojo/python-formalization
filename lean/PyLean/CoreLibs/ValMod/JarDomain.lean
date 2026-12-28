import PyLean.CoreLibs.ValMod.JarCookie

/-! # `DefaultCookiePolicy.set_ok_domain` on actual values (`Lib/http/cookiejar.py:1023-1084`) -/

namespace PyLean.CoreLibs.ValMod.Jd

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.CoreLibs.ValMod.Jt (rfind rfind_none rfind_some)

/-- The answers of `is_blocked`, `is_not_allowed`, `domain_match(erhn, domain)` and `IPV4_RE.search(req_host)`;
`str.lower`; the two texts of `eff_request_host`; the policy; the cookie -/
structure In where
  blocked : Bool
  notAllowed : Bool
  dmatch : T → T → Bool
  ipv4 : T → Bool
  lower : T → T
  reqHost : T
  erhn : T
  strictDomain : Bool
  strictNs : Nat
  specified : Bool
  domain : T
  version : Int

def slds : List T := [cs "co", cs "ac", cs "com", cs "edu", cs "org", cs "net", cs "gov", cs "mil", cs "int", cs "aero", cs "biz", cs "cat", cs "coop",
  cs "info", cs "jobs", cs "mobi", cs "museum", cs "name", cs "pro", cs "travel", cs "eu", cs "tv", cs "or", cs "nom", cs "sch", cs "web"]
/-- The test of `:1034-1053` -/
def countryBody (lower : T → T) (d : T) : Bool :=
  match rfind 46 d with
  | none => false
  | some i => match rfind 46 (d.take i) with
    | some 0 =>
      let tld := d.drop (i + 1)
      let sld := (d.drop 1).take (i - 1)
      slds.contains (lower sld) && decide (tld.length = 2)
    | _ => false
def dotLocal : T := cs ".local"
def setOkDomain (x : In) : Bool :=
  if x.blocked then false
  else if x.notAllowed then false
  else if x.specified then
    if x.strictDomain && decide (x.domain.count 46 ≥ 2) && countryBody x.lower x.domain then false
    else
      let undotted := if x.domain.head? = some 46 then x.domain.drop 1 else x.domain
      let embedded := undotted.contains 46
      if !embedded && !dotLocal.isSuffixOf x.erhn then false
      else if x.version = 0 ∧ (¬(x.domain.isSuffixOf x.erhn = true ∨ (undotted ++ dotLocal).isSuffixOf x.erhn = true) ∧ (¬x.erhn.head? = some 46 ∧ ¬x.domain.isSuffixOf (46 :: x.erhn) = true)) then false
      else if (x.version > 0 ∨ x.strictNs &&& 4 ≠ 0) ∧ ¬x.dmatch x.erhn x.domain = true then false
      else if (x.version > 0 ∨ x.strictNs &&& 1 ≠ 0) ∧ ((if x.domain.length = 0 then [] else x.reqHost.take (x.reqHost.length - x.domain.length)).contains 46 = true ∧ ¬x.ipv4 x.reqHost = true) then false
      else true
  else true

/-- A domain like .co.uk: a dot, one of the known names in any case, a dot, two characters that are no dots -/
def Country (lower : T → T) (d : T) : Prop := ∃ sld tld, d = 46 :: (sld ++ 46 :: tld) ∧ 46 ∉ sld ∧ 46 ∉ tld ∧ lower sld ∈ slds ∧ tld.length = 2
/-- `u` is the domain without a dot at its start. -/
def Undotted (d u : T) : Prop := d = 46 :: u ∨ (d = u ∧ ∀ r, d ≠ 46 :: r)
/-- **`set_ok_domain(cookie, request)`** is True exactly if the domain is not blocked and is allowed, and, if the
cookie names its domain: (1) under strict_domain it is not like .co.uk; (2) it has a dot after its first
character, or the host ends with .local; (3) for version 0, the host, or a dot and the host, ends with the domain,
or the host with the domain without its first dot and .local, or the host begins with a dot; (4) for version 1, or with
the flag DomainRFC2965Match, the host domain-matches it; (5) for version 1, or with DomainStrictNoDots, no dot is
in the host before as many characters as the domain has, unless the host is an IPv4 address. -/
def DomainSpec (F : In → Bool) : Prop := ∀ x u, Undotted x.domain u → 0 ≤ x.version →
  (F x = true ↔ x.blocked = false ∧ x.notAllowed = false ∧ (x.specified = true →
    (x.strictDomain = true → ¬Country x.lower x.domain) ∧
    (46 ∈ u ∨ dotLocal <:+ x.erhn) ∧
    (x.version = 0 → x.domain <:+ 46 :: x.erhn ∨ (u ++ dotLocal) <:+ x.erhn ∨ ∃ r, x.erhn = 46 :: r) ∧
    (0 < x.version ∨ x.strictNs.testBit 2 = true → x.dmatch x.erhn x.domain = true) ∧
    (0 < x.version ∨ x.strictNs.testBit 0 = true → x.ipv4 x.reqHost = true ∨ ∀ a b, x.reqHost = a ++ b → b.length = x.domain.length → x.domain ≠ [] → 46 ∉ a)))

theorem country_iff (lower : T → T) (d : T) : (decide (d.count 46 ≥ 2) && countryBody lower d) = true ↔ Country lower d := by
  constructor
  · intro h
    rw [Bool.and_eq_true] at h
    have h := h.2
    unfold countryBody at h
    cases e : rfind 46 d with
    | none => rw [e] at h; cases h
    | some i =>
      rw [e] at h; dsimp only at h
      obtain ⟨a, b, h1, h2, h3⟩ := rfind_some e
      have ta : d.take i = a := by rw [h1, ← h3, List.take_left]
      rw [ta] at h
      cases e2 : rfind 46 a with
      | none => rw [e2] at h; cases h
      | some j =>
        rw [e2] at h
        cases j with
        | succ j => cases h
        | zero =>
          obtain ⟨a', s, h4, h5, h6⟩ := rfind_some e2
          have : a' = [] := List.length_eq_zero_iff.1 h6
          subst this
          simp only [List.nil_append] at h4; subst h4
          have t1 : d.drop (i + 1) = b := by rw [h1, ← h3]; simp
          have t2 : (d.drop 1).take (i - 1) = s := by rw [h1, ← h3]; simp
          rw [t1, t2] at h
          simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
          exact ⟨s, b, by simpa using h1, h5, h2, h.1, h.2⟩
  · rintro ⟨s, b, rfl, h5, h2, h3, h4⟩
    have uniq : ∀ {t a c : T} {i : Nat}, t = a ++ 46 :: c → 46 ∉ c → rfind 46 t = some i → i = a.length := by
      intro t a c i h1 h2 h
      obtain ⟨a', c', h3, h4, h5⟩ := rfind_some h
      rw [h1] at h3
      rcases List.append_eq_append_iff.1 h3 with ⟨m, q1, q2⟩ | ⟨m, q1, q2⟩
      · cases m with
        | nil => simp at q1; rw [← h5, q1]
        | cons x m => simp at q2; exact absurd (by rw [q2.2]; simp) h2
      · cases m with
        | nil => simp at q1; rw [← h5, q1]
        | cons x m => simp at q2; exact absurd (by rw [q2.2]; simp) h4
    have some_of : ∀ {t : T}, 46 ∈ t → ∃ i, rfind 46 t = some i := fun {t} h => by
      cases e : rfind 46 t with
      | none => exact absurd h (rfind_none e)
      | some i => exact ⟨i, rfl⟩
    rw [Bool.and_eq_true]
    refine ⟨by simp [List.count_append]; omega, ?_⟩
    obtain ⟨i, hi⟩ := some_of (t := 46 :: (s ++ 46 :: b)) (by simp)
    have hi' := uniq (a := 46 :: s) (c := b) (by simp) h2 hi
    unfold countryBody
    rw [hi]; dsimp only
    have ta : (46 :: (s ++ 46 :: b)).take i = 46 :: s := by rw [hi']; simp
    rw [ta]
    obtain ⟨j, hj⟩ := some_of (t := 46 :: s) (by simp)
    have hj' := uniq (a := []) (c := s) (by simp) h5 hj
    rw [hj, hj']
    simp only [List.length_nil]
    have t1 : (46 :: (s ++ 46 :: b)).drop (i + 1) = b := by rw [hi']; simp
    have t2 : ((46 :: (s ++ 46 :: b)).drop 1).take (i - 1) = s := by rw [hi']; simp
    rw [t1, t2]; simp [h3, h4]

theorem bit (n : Nat) : (n &&& 4 ≠ 0 ↔ n.testBit 2 = true) ∧ (n &&& 1 ≠ 0 ↔ n.testBit 0 = true) := by
  have h : ∀ k, n &&& 2 ^ k ≠ 0 ↔ n.testBit k = true := fun k => by
    constructor
    · intro h
      refine Classical.byContradiction fun h2 => h (Nat.eq_of_testBit_eq fun i => ?_)
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases e : k = i
      · subst e; simp [h2]
      · simp [e]
    · intro h h2
      have := congrArg (·.testBit k) h2
      simp [Nat.testBit_and, Nat.testBit_two_pow, h] at this
  exact ⟨h 2, h 0⟩

theorem prefix_iff (h d : T) : (if d.length = 0 then [] else h.take (h.length - d.length)).contains 46 = true ↔ ¬∀ a b, h = a ++ b → b.length = d.length → d ≠ [] → 46 ∉ a := by
  by_cases c : d = []
  · subst c; simp
  · rw [if_neg (by simpa using c), List.contains_iff_mem]
    constructor
    · intro h1 h2
      by_cases l : d.length ≤ h.length
      · exact h2 _ (h.drop (h.length - d.length)) (List.take_append_drop _ _).symm (by rw [List.length_drop]; omega) c h1
      · rw [show h.length - d.length = 0 by omega] at h1; simp at h1
    · intro h1
      refine Classical.byContradiction fun h2 => h1 fun a b e l _ h3 => h2 ?_
      rw [e, show (a ++ b).length - d.length = a.length by rw [List.length_append]; omega, List.take_left]; exact h3

theorem domain_spec : DomainSpec setOkDomain := by
  intro x u hu hv
  have h1 : (if x.domain.head? = some 46 then x.domain.drop 1 else x.domain) = u := by
    rcases hu with h | ⟨h, h2⟩
    · rw [h]; rfl
    · rw [← h]
      cases e : x.domain with
      | nil => rfl
      | cons a r => rw [if_neg]; intro h3; simp at h3; exact h2 r (by rw [e, h3])
  have h2 : (x.strictDomain && decide (x.domain.count 46 ≥ 2) && countryBody x.lower x.domain) = true ↔ x.strictDomain = true ∧ Country x.lower x.domain := by
    rw [Bool.and_assoc, Bool.and_eq_true, country_iff]
  have h3 : (!u.contains 46 && !dotLocal.isSuffixOf x.erhn) = true ↔ ¬(46 ∈ u ∨ dotLocal <:+ x.erhn) := by
    rw [not_or, ← List.isSuffixOf_iff_suffix, ← List.contains_iff_mem]; cases u.contains 46 <;> cases dotLocal.isSuffixOf x.erhn <;> decide
  have h4 : x.erhn.head? = some 46 ↔ ∃ r, x.erhn = 46 :: r := by cases x.erhn <;> simp
  have h5 : (x.domain <:+ x.erhn) → x.domain <:+ 46 :: x.erhn := fun ⟨p, h⟩ => ⟨46 :: p, by rw [← h]; rfl⟩
  have hb := bit x.strictNs
  unfold setOkDomain
  dsimp only
  rw [h1]
  cases x.blocked with
  | true => simp
  | false =>
  cases x.notAllowed with
  | true => simp
  | false =>
  cases x.specified with
  | false => simp
  | true =>
  simp only [Bool.false_eq_true, if_false, if_true, true_and, forall_const]
  by_cases c1 : x.strictDomain = true ∧ Country x.lower x.domain
  · rw [if_pos (h2.2 c1)]; simp only [Bool.false_eq_true, false_iff]; exact fun h => h.1 c1.1 c1.2
  rw [if_neg (fun h => c1 (h2.1 h))]
  rcases Classical.em (¬(46 ∈ u ∨ dotLocal <:+ x.erhn)) with c2 | c2
  · rw [if_pos (h3.2 c2)]; simp only [Bool.false_eq_true, false_iff]; exact fun h => c2 h.2.1
  have c2 := Classical.not_not.1 c2
  rw [if_neg (fun h => h3.1 h c2)]
  have c1' : x.strictDomain = true → ¬Country x.lower x.domain := fun a b => c1 ⟨a, b⟩
  split
  · rename_i h; simp only [List.isSuffixOf_iff_suffix, h4] at h; simp only [Bool.false_eq_true, false_iff]
    rintro ⟨_, _, h6, _⟩; rcases h6 h.1 with h6 | h6 | h6
    · exact h.2.2.2 h6
    · exact h.2.1 (.inr h6)
    · exact h.2.2.1 h6
  rename_i n3
  simp only [List.isSuffixOf_iff_suffix, h4] at n3
  have c3 : x.version = 0 → x.domain <:+ 46 :: x.erhn ∨ (u ++ dotLocal) <:+ x.erhn ∨ ∃ r, x.erhn = 46 :: r := fun h0 =>
    Classical.byContradiction fun h => n3 ⟨h0, fun h6 => h (h6.elim (fun h => .inl (h5 h)) fun h => .inr (.inl h)), fun h6 => h (.inr (.inr h6)), fun h6 => h (.inl h6)⟩
  split
  · rename_i h; rw [hb.1] at h; simp only [Bool.false_eq_true, false_iff]; exact fun h6 => h.2 (h6.2.2.2.1 h.1)
  rename_i n4
  rw [hb.1] at n4
  have hp := prefix_iff x.reqHost x.domain
  generalize (if x.domain.length = 0 then [] else x.reqHost.take (x.reqHost.length - x.domain.length)).contains 46 = P at hp ⊢
  split
  · rename_i h; rw [hb.2, hp] at h; simp only [Bool.false_eq_true, false_iff]; exact fun h6 => (h6.2.2.2.2 h.1).elim h.2.2 h.2.1
  rename_i n5
  rw [hb.2, hp] at n5
  simp only [true_iff]
  exact ⟨c1', c2, c3, fun h => Classical.byContradiction fun h6 => n4 ⟨h, h6⟩, fun h => Classical.byContradiction fun h6 => n5 ⟨h, fun h7 => h6 (.inr h7), fun h7 => h6 (.inl h7)⟩⟩

namespace Wrong

def x0 : In := ⟨false, false, fun _ _ => true, fun _ => false, id, cs "a.b.example.com", cs "a.b.example.com", true, 0, true, cs ".example.com", 0⟩
/-- The names of countries are looked at without strict_domain too. -/
def dStrict (x : In) : Bool := setOkDomain { x with strictDomain := true }
/-- The host has to end with the domain with its dot: example.com may not set .example.com. -/
def dDot (x : In) : Bool := setOkDomain x && (!x.specified || x.domain.isSuffixOf x.erhn)
/-- A domain without a dot inside is accepted. -/
def dEmbedded (x : In) : Bool := setOkDomain x || (!x.blocked && !x.notAllowed && decide (x.version = 0) && x.domain.isSuffixOf (46 :: x.erhn) && decide (x.strictNs = 0) && !x.strictDomain)
/-- The rule for the dots in the host is used for version 0 too. -/
def dPrefix (x : In) : Bool := setOkDomain { x with strictNs := x.strictNs ||| 1 }
/-- The host is not looked at if the cookie has version 1. -/
def dMatch (x : In) : Bool := setOkDomain (if x.version > 0 then { x with dmatch := fun _ _ => true } else x)
theorem no (F : In → Bool) (x : In) (u : T) (hu : Undotted x.domain u) (hv : 0 ≤ x.version) (h : F x ≠ setOkDomain x) : ¬DomainSpec F := fun hF => h (by
  have := (hF x u hu hv).trans (domain_spec x u hu hv).symm
  rw [Bool.eq_iff_iff]; exact this)
theorem not_dStrict : ¬DomainSpec dStrict := no _ { x0 with strictDomain := false, domain := cs ".co.uk", erhn := cs "a.co.uk" } (cs "co.uk") (.inl rfl) (by decide) (by decide +kernel)
theorem not_dDot : ¬DomainSpec dDot := no _ { x0 with erhn := cs "example.com" } (cs "example.com") (.inl rfl) (by decide) (by decide +kernel)
theorem not_dEmbedded : ¬DomainSpec dEmbedded := no _ { x0 with strictDomain := false, domain := cs ".com" } (cs "com") (.inl rfl) (by decide) (by decide +kernel)
theorem not_dPrefix : ¬DomainSpec dPrefix := no _ x0 (cs "example.com") (.inl rfl) (by decide) (by decide +kernel)
theorem not_dMatch : ¬DomainSpec dMatch := no _ { x0 with version := 1, dmatch := fun _ _ => false, reqHost := cs "b.example.com" } (cs "example.com") (.inl rfl) (by decide) (by decide +kernel)

end Wrong

def SetOkDomainValues : Prop := DomainSpec setOkDomain
theorem setOkDomainValues : SetOkDomainValues := domain_spec

end PyLean.CoreLibs.ValMod.Jd
