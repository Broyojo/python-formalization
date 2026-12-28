import PyLean.CoreLibs.ValMod.MgType
import PyLean.CoreLibs.ValMod.EnVal
import PyLean.TextLibs.UrlLegacy

/-! # Proxies, hosts and file paths of `Lib/urllib/request.py` on actual texts

Each body is written line by line over texts (lists of code points); the specification is a relation
or a grammar on the arguments, and takes the function as a parameter, so that wrong bodies are refuted
by the same statement (`UqProxyWrong.lean`). -/

namespace PyLean.CoreLibs.ValMod.Uq

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.TextLibs.Url (splitport splitOn isAsciiDigit)

/-! ## What the words of the statements mean -/

/-- `t` is `h`, a colon, and digits or nothing. -/
def Ported (t h : T) : Prop := ∃ d : T, t = h ++ 58 :: d ∧ ∀ c ∈ d, 48 ≤ c ∧ c ≤ 57
/-- `h` is the text `t` without a port. -/
def NoPort (t h : T) : Prop := Ported t h ∨ (h = t ∧ ∀ h', ¬Ported t h')

theorem dig (c : Nat) : isAsciiDigit c = true ↔ 48 ≤ c ∧ c ≤ 57 := by
  simp [isAsciiDigit]
theorem noPort_iff (t h : T) : NoPort t h ↔ h = (splitport t).1 := by
  have hd : ∀ d : T, (∀ c ∈ d, 48 ≤ c ∧ c ≤ 57) → 58 ∉ d := fun d h1 h2 => by have := h1 _ h2; omega
  have hp : ∀ h', Ported t h' → (splitport t).1 = h' := by
    rintro h' ⟨d, rfl, h1⟩
    have h2 : d.all isAsciiDigit = true := List.all_eq_true.2 fun c hc => (dig c).2 (h1 c hc)
    simp only [splitport, TextLibs.Url.rpart_of 58 h' d (hd d h1), h2, if_true]
  have ho : (∀ h', ¬Ported t h') → (splitport t).1 = t := by
    intro hn
    unfold splitport
    cases hr : TextLibs.Url.rpart 58 t with
    | mk a b => cases a with
      | none => rfl
      | some a =>
        by_cases hb : b.all isAsciiDigit = true
        · exact absurd ⟨b, (TextLibs.Url.rpart_some hr).1, fun c hc => (dig c).1 (List.all_eq_true.1 hb c hc)⟩ (hn a)
        · simp only [hb, Bool.false_eq_true, if_false]
  constructor
  · rintro (h1 | ⟨rfl, h1⟩)
    · exact (hp h h1).symm
    · exact (ho h1).symm
  · rintro rfl
    by_cases hx : ∃ h', Ported t h'
    · obtain ⟨h', h1⟩ := hx; rw [hp h' h1]; exact .inl h1
    · have := fun h' h1 => hx ⟨h', h1⟩
      exact .inr ⟨ho this, this⟩

/-- `s` is an item of the list `l` with separators `d`, without the white space around it. -/
def Item (d : Nat) (l s : T) : Prop := ∃ p, Field d p l ∧ Mg.Trim p s

theorem item_iff (d : Nat) (l s : T) : Item d l s ↔ ∃ p ∈ splitOn [d] l, s = strip p := by
  unfold Item
  simp only [← mem_split]
  exact ⟨fun ⟨p, h1, h2⟩ => ⟨p, h1, Mg.trim_one h2⟩, fun ⟨p, h1, h2⟩ => ⟨p, h1, h2 ▸ Mg.trim_ex p⟩⟩

/-! ## `proxy_bypass_environment` (`:1923-1955`) -/

def ends (s t : T) : Bool := decide (s.length ≤ t.length ∧ t.drop (t.length - s.length) = s)
theorem ends_iff (s t : T) : ends s t = true ↔ ∃ a, t = a ++ s := by
  unfold ends
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨_, h2⟩; exact ⟨t.take (t.length - s.length), by conv => lhs; rw [← List.take_append_drop (t.length - s.length) t, h2]⟩
  · rintro ⟨a, rfl⟩; simp

def bypLoop (lw : T → T) (host hostonly : T) : List T → Bool
  | [] => false
  | name :: r =>
    let name := strip name
    if name ≠ [] then
      let name := lw (name.dropWhile (· = 46))
      if hostonly = name ∨ host = name then true
      else
        let name := 46 :: name
        if ends name hostonly ∨ ends name host then true else bypLoop lw host hostonly r
    else bypLoop lw host hostonly r

/-- `env` is what `getproxies_environment()` gives; `proxies` may be `None`. -/
def bypassEnv (lw : T → T) (env : Rp.Dic) (host : T) (proxies : Option Rp.Dic) : Bool :=
  match En.look (proxies.getD env) (cs "no") with
  | none => false
  | some no =>
    if no = [42] then true
    else
      let host := lw host
      bypLoop lw host (splitport host).1 (splitOn [44] no)

/-- `n` is `s` without the dots that it begins with. -/
def Undotted (s n : T) : Prop := ∃ dots, s = dots ++ n ∧ (∀ c ∈ dots, c = 46) ∧ n.head? ≠ some 46
/-- The host is that of the item, or below it: with or without its port it is the item's name or ends
with a dot and this name, all in lower case. -/
def Below (lw : T → T) (host s : T) : Prop :=
  ∃ n h, Undotted s n ∧ (h = lw host ∨ NoPort (lw host) h) ∧ (h = lw n ∨ ∃ a, h = a ++ 46 :: lw n)
/-- The answer for a value of `no_proxy`. -/
def Bypassed (lw : T → T) (host : T) : Option T → Prop
  | none => False
  | some no => no = [42] ∨ ∃ s, Item 44 no s ∧ s ≠ [] ∧ Below lw host s

theorem undotted_iff (s n : T) : Undotted s n ↔ n = s.dropWhile (· = 46) := by
  constructor
  · rintro ⟨d, rfl, h1, h2⟩
    exact ((Wo.dropW_split (· = 46) d n (fun c hc => by simpa using h1 c hc)
      (fun c hc => by simp; rintro rfl; exact h2 hc)).1).symm
  · rintro rfl
    refine ⟨s.takeWhile (· = 46), List.takeWhile_append_dropWhile.symm, fun c hc => ?_, fun h => ?_⟩
    · simpa using Wo.takeW_all (· = 46) s c hc
    · have := Wo.dropW_head (· = 46) s 46 h; simp at this

theorem below_iff (lw : T → T) (host s : T) : Below lw host s ↔
    ∃ h, (h = lw host ∨ h = (splitport (lw host)).1) ∧
      (h = lw (s.dropWhile (· = 46)) ∨ ends (46 :: lw (s.dropWhile (· = 46))) h = true) := by
  unfold Below
  simp only [undotted_iff, noPort_iff, ends_iff]
  exact ⟨fun ⟨n, h, h1, h2, h3⟩ => ⟨h, h2, h1 ▸ h3⟩, fun ⟨h, h2, h3⟩ => ⟨_, h, rfl, h2, h3⟩⟩

theorem bypLoop_iff (lw : T → T) (host : T) (l : List T) :
    bypLoop lw (lw host) (splitport (lw host)).1 l = true ↔
      ∃ p ∈ l, strip p ≠ [] ∧ Below lw host (strip p) := by
  induction l with
  | nil => simp [bypLoop]
  | cons p l ih =>
    simp only [List.mem_cons, exists_eq_or_imp, bypLoop]
    by_cases h : strip p = []
    · simp only [h, ne_eq, not_true, if_false, false_and, false_or, ih]
    · simp only [ne_eq, h, not_false_iff, if_true, true_and]
      rw [← ih, below_iff]
      generalize lw ((strip p).dropWhile _) = n
      by_cases h1 : (splitport (lw host)).1 = n ∨ lw host = n
      · simp only [h1, if_true, true_iff]
        rcases h1 with h1 | h1
        · exact .inl ⟨_, .inr rfl, .inl h1⟩
        · exact .inl ⟨_, .inl rfl, .inl h1⟩
      · rw [if_neg h1]
        by_cases h2 : ends (46 :: n) (splitport (lw host)).1 = true ∨ ends (46 :: n) (lw host) = true
        · simp only [h2, if_true, true_iff]
          rcases h2 with h2 | h2
          · exact .inl ⟨_, .inr rfl, .inr h2⟩
          · exact .inl ⟨_, .inl rfl, .inr h2⟩
        · rw [if_neg h2]
          refine ⟨.inr, ?_⟩
          rintro (⟨h', rfl | rfl, h4 | h4⟩ | h3)
          · exact absurd (.inr h4) h1
          · exact absurd (.inr h4) h2
          · exact absurd (.inl h4) h1
          · exact absurd (.inl h4) h2
          · exact h3

/-- **`proxy_bypass_environment(host, proxies)`** is true exactly if the value of `no` in `proxies`, or
in the environment's proxies if `proxies` is `None`, is `*` or has an item that the host is below. -/
def BypassEnvSpec (F : (T → T) → Rp.Dic → T → Option Rp.Dic → Bool) : Prop :=
  ∀ lw env host, (∀ d, F lw env host (some d) = true ↔ Bypassed lw host (En.look d (cs "no"))) ∧
    (F lw env host none = true ↔ Bypassed lw host (En.look env (cs "no")))

theorem bypassEnv_iff (lw : T → T) (env : Rp.Dic) (host : T) (p : Option Rp.Dic) :
    bypassEnv lw env host p = true ↔ Bypassed lw host (En.look (p.getD env) (cs "no")) := by
  unfold bypassEnv
  cases En.look (p.getD env) (cs "no") with
  | none => simp [Bypassed]
  | some no =>
    simp only [Bypassed]
    by_cases h : no = [42]
    · simp [h]
    · simp only [h, if_false, false_or, bypLoop_iff, item_iff]
      exact ⟨fun ⟨p, h1, h2, h3⟩ => ⟨_, ⟨p, h1, rfl⟩, h2, h3⟩, fun ⟨_, ⟨p, h1, rfl⟩, h2, h3⟩ => ⟨p, h1, h2, h3⟩⟩

theorem bypassEnv_spec : BypassEnvSpec bypassEnv :=
  fun lw env host => ⟨fun d => bypassEnv_iff lw env host (some d), bypassEnv_iff lw env host none⟩

/-! ## `_proxy_bypass_winreg_override` (`:2024-2045`) -/

def winLoop (fm : T → T → Bool) (host : T) : List T → Bool
  | [] => false
  | test :: r =>
    let test := strip test
    if test = cs "<local>" then if 46 ∉ host then true else winLoop fm host r
    else if fm host test then true else winLoop fm host r
def winreg (fm : T → T → Bool) (host override : T) : Bool := winLoop fm (splitport host).1 (splitOn [59] override)

/-- **`_proxy_bypass_winreg_override(host, override)`** is true exactly if an item between the
semicolons is `<local>` and the host without its port has no dot, or is another text that `fnmatch`
takes for the host without its port. -/
def WinregSpec (F : (T → T → Bool) → T → T → Bool) : Prop := ∀ fm host override h, NoPort host h →
  (F fm host override = true ↔ ∃ s, Item 59 override s ∧ ((s = cs "<local>" ∧ 46 ∉ h) ∨ (s ≠ cs "<local>" ∧ fm h s = true)))

theorem winreg_spec : WinregSpec winreg := by
  intro fm host override h hh
  rw [noPort_iff] at hh; subst hh
  simp only [item_iff, winreg]
  generalize splitOn [59] override = l
  generalize (splitport host).1 = h
  have : winLoop fm h l = true ↔ ∃ p ∈ l, (strip p = cs "<local>" ∧ 46 ∉ h) ∨ (strip p ≠ cs "<local>" ∧ fm h (strip p) = true) := by
    induction l with
    | nil => simp [winLoop]
    | cons p l ih =>
      simp only [List.mem_cons, exists_eq_or_imp, winLoop]
      by_cases h1 : strip p = cs "<local>"
      · by_cases h2 : 46 ∈ h <;> simp [h1, h2, ih]
      · by_cases h2 : fm h (strip p) = true <;> simp [h1, h2, ih]
  rw [this]
  exact ⟨fun ⟨p, h1, h2⟩ => ⟨_, ⟨p, h1, rfl⟩, h2⟩, fun ⟨_, ⟨p, h1, rfl⟩, h2⟩ => ⟨p, h1, h2⟩⟩

/-! ## `proxy_bypass` and `getproxies` on macOS (`:2065-2076`, `:2078-2079`)

`E` is the environment, `sys` is `proxy_bypass_macosx_sysconf`, `macos` is what
`getproxies_macosx_sysconf()` gives; both may raise. -/

variable {X : Type}

def bypassMac (lw : T → T) (E : Rp.Dic) (sys : T → Except X Bool) (host : T) : Except (V ⊕ X) Bool :=
  match En.envF lw E with
  | .error e => .error (.inl e)
  | .ok proxies =>
    if proxies ≠ [] then .ok (bypassEnv lw proxies host (some proxies))
    else match sys host with | .ok b => .ok b | .error e => .error (.inr e)
def proxiesMac (lw : T → T) (E : Rp.Dic) (macos : Except X Rp.Dic) : Except (V ⊕ X) Rp.Dic :=
  match En.envF lw E with
  | .error e => .error (.inl e)
  | .ok d => if d ≠ [] then .ok d else match macos with | .ok d => .ok d | .error e => .error (.inr e)

/-- `(k, v)` is a proxy of the environment `E`: the last `<k>_proxy` in lower case, or, if there is
none, the last one in any case that is not empty (and not for `http` in a CGI script). -/
def EnvProxy (lw : T → T) (E : Rp.Dic) (k v : T) : Prop :=
  v ≠ [] ∧ (En.Last E (fun q => En.Low lw k q.1) v ∨
    (∀ q ∈ E, ¬En.Low lw k q.1) ∧ (k = cs "http" → ∀ q ∈ E, q.1 ≠ cs "REQUEST_METHOD") ∧
      En.Last E (fun q => En.AnyC lw k q.1 ∧ q.2 ≠ []) v)

/-- **`proxy_bypass(host)`**: if the environment has any proxy (also only a `no_proxy`), the rule of
`no_proxy` with its value there; the answer of the system's settings only if there is none.
**`getproxies()`**: the proxies of the environment, if there are any, else those of the system. -/
def MacSpec (F : (T → T) → Rp.Dic → (T → Except X Bool) → T → Except (V ⊕ X) Bool)
    (G : (T → T) → Rp.Dic → Except X Rp.Dic → Except (V ⊕ X) Rp.Dic) : Prop :=
  ∀ lw E sys macos host, lw (cs "proxy") = cs "proxy" → (E.map Prod.fst).Nodup →
    ((∃ k v, EnvProxy lw E k v) →
      (∃ b, F lw E sys host = .ok b ∧ (b = true ↔ ∃ no, EnvProxy lw E (cs "no") no ∧ Bypassed lw host (some no))) ∧
      ∃ d, G lw E macos = .ok d ∧ (d.map Prod.fst).Nodup ∧ ∀ k v, (k, v) ∈ d ↔ EnvProxy lw E k v) ∧
    ((∀ k v, ¬EnvProxy lw E k v) →
      (∀ b, sys host = .ok b → F lw E sys host = .ok b) ∧ (∀ e, sys host = .error e → F lw E sys host = .error (.inr e)) ∧
      (∀ d, macos = .ok d → G lw E macos = .ok d) ∧ ∀ e, macos = .error e → G lw E macos = .error (.inr e))

theorem mac_spec : MacSpec (X := X) bypassMac proxiesMac := by
  intro lw E sys macos host hl hn
  obtain ⟨d, h1, h2, h3⟩ := En.envLaw_proven lw E hl hn
  have h3 : ∀ k v, (k, v) ∈ d ↔ EnvProxy lw E k v := h3
  refine ⟨fun ⟨k, v, hk⟩ => ?_, fun h => ?_⟩
  · have hd : d ≠ [] := by rintro rfl; cases (h3 k v).2 hk
    refine ⟨⟨_, by simp only [bypassMac, h1, hd, ne_eq, not_false_iff, if_true]; rfl, ?_⟩, d, by simp only [proxiesMac, h1, hd, ne_eq, not_false_iff, if_true], h2, h3⟩
    rw [bypassEnv_iff]
    simp only [Option.getD_some, ← h3, En.mem_look d h2]
    cases En.look d (cs "no") with
    | none => simp [Bypassed]
    | some no => simp
  · have hd : d = [] := by
      cases d with
      | nil => rfl
      | cons p d => exact absurd ((h3 p.1 p.2).1 (by simp)) (h _ _)
    subst hd
    refine ⟨fun b hb => ?_, fun e he => ?_, fun d hd => ?_, fun e he => ?_⟩ <;> simp [bypassMac, proxiesMac, h1, *]

/-! ## `_is_local_authority` (`:1499-1517`)

`hostname` is `socket.gethostname()` and `addr` is `socket.gethostbyname`, `none` if they raise one of
the caught exceptions; `names` is `FileHandler().get_names()`. -/

def isLocal (hostname : Option T) (addr : T → Option T) (names : List T) (authority : T) (resolve : Bool) : Bool :=
  if authority = [] ∨ authority = cs "localhost" then true
  else if (match hostname with | some h => decide (authority = h) | none => false) then true
  else if !resolve then false
  else match addr authority with
    | none => false
    | some a => names.contains a

/-- **`_is_local_authority(authority, resolve)`** is true exactly for the empty authority, `localhost`,
the name of the host, and, if `resolve` is true, a name whose address is one of this host. -/
def IsLocalSpec (F : Option T → (T → Option T) → List T → T → Bool → Bool) : Prop :=
  ∀ hostname addr names authority resolve, F hostname addr names authority resolve = true ↔
    (authority = [] ∨ authority = cs "localhost" ∨ hostname = some authority ∨
      (resolve = true ∧ ∃ a, addr authority = some a ∧ a ∈ names))

theorem isLocal_spec : IsLocalSpec isLocal := by
  intro hostname addr names authority resolve
  unfold isLocal
  by_cases h1 : authority = [] ∨ authority = cs "localhost"
  · rw [if_pos h1]; simp only [true_iff]; rcases h1 with h | h <;> simp [h]
  · rw [if_neg h1]
    have h2 : ¬authority = [] := fun h => h1 (.inl h)
    have h3 : ¬authority = cs "localhost" := fun h => h1 (.inr h)
    simp only [h2, h3, false_or]
    cases hostname with
    | none => cases resolve <;> cases h4 : addr authority <;> simp
    | some n =>
      by_cases h5 : authority = n
      · simp [h5]
      · have : ¬n = authority := fun h => h5 h.symm
        cases resolve <;> cases h4 : addr authority <;> simp [h5, this]

/-! ## `_parse_proxy` (`:729-760`) -/

/-- `t.find(c, i)`, `none` for -1 -/
def findFrom (c i : Nat) (t : T) : Option Nat :=
  if c ∈ t.drop i then some (i + ((t.drop i).takeWhile (· ≠ c)).length) else none
abbrev Four := Option T × Option T × Option T × T
/-- `scheme` is `_splittype(proxy)`, `userinfo` `_splituser` and `_splitpasswd`. -/
def parseProxy (proxy : T) : Except V Four :=
  match TextLibs.Url.splittype proxy with
  | .error e => .error (.exc e.className [])
  | .ok (scheme, r) => do
    let (scheme, authority) ← (
      if ¬(r.take 1 = [47]) then pure (none, proxy)
      else if ¬(r.take 2 = [47, 47]) then
        throw (.exc "ValueError" [.str (cs "proxy URL with no authority: " ++ UnicodeObj.unicodeRepr proxy)])
      else
        let e := if 64 ∈ r then findFrom 47 ((findFrom 64 0 r).getD 0) r else findFrom 47 2 r
        pure (scheme, match e with | none => r.drop 2 | some e => (r.take e).drop 2) : Except V (Option T × T))
    match TextLibs.Url.splituser authority with
    | (some u, hostport) => let (user, pw) := TextLibs.Url.splitpasswd u; return (scheme, some user, pw, hostport)
    | (none, hostport) => return (scheme, none, none, hostport)

/-- The authority `a` is `user:password@host`, `user@host` or `host`: the host begins after the last
`@`, and the password after the first colon before it. -/
inductive Auth : T → Option T → Option T → T → Prop
  | host {h} : 64 ∉ h → Auth h none none h
  | user {u h} : 64 ∉ h → 58 ∉ u → Auth (u ++ 64 :: h) (some u) none h
  | pass {u p h} : 64 ∉ h → 58 ∉ u → Auth (u ++ 58 :: p ++ 64 :: h) (some u) (some p) h
/-- `t` is a URL: letters without `/` and `:`, at least one, a colon, and `r`. -/
def Url (t s r : T) : Prop := t = s ++ 58 :: r ∧ s ≠ [] ∧ ∀ c ∈ s, c ≠ 47 ∧ c ≠ 58
/-- After `//`: the authority `a` ends at the first slash after the first `@`, or, without an `@`, at
the first slash, or with the text. -/
def Upto (r a : T) : Prop := ∃ b, r = a ++ b ∧ (b = [] ∨ b.head? = some 47) ∧
  ((64 ∉ r ∧ 47 ∉ a) ∨ ∃ p q, a = p ++ 64 :: q ∧ 64 ∉ p ∧ 47 ∉ q)

/-- **`_parse_proxy(proxy)`**: every text is a URL `s:r` or no URL; if what follows the colon (or the
whole text) begins with `//`, the scheme in lower case and the parts of the authority there; if it
begins with only one slash, `ValueError`; else no scheme and the parts of the whole text. -/
def ParseProxySpec (F : T → Except V Four) : Prop := ∀ proxy scheme r,
  ((∃ s, Url proxy s r ∧ UnicodeObj.unicodeLower s = .ok (scheme.getD []) ∧ scheme ≠ none) ∨ ((∀ s r, ¬Url proxy s r) ∧ r = proxy ∧ scheme = none)) →
  (∀ u p h, r.head? ≠ some 47 → Auth proxy u p h → F proxy = .ok (none, u, p, h)) ∧
  (∀ x, r = 47 :: x → x.head? ≠ some 47 →
    F proxy = .error (.exc "ValueError" [.str (cs "proxy URL with no authority: " ++ UnicodeObj.unicodeRepr proxy)])) ∧
  ∀ x a u p h, r = 47 :: 47 :: x → Upto x a → Auth a u p h → F proxy = .ok (scheme, u, p, h)

/-- No text is left out: each has its scheme, its rest and its parts. -/
theorem auth_total (a : T) : ∃ u p h, Auth a u p h := by
  cases hr : TextLibs.Url.splituser a with
  | mk u h => cases u with
    | none => obtain ⟨rfl, h2⟩ := TextLibs.Url.rpart_none hr; exact ⟨_, _, _, .host h2⟩
    | some u =>
      obtain ⟨rfl, h2⟩ := TextLibs.Url.rpart_some hr
      by_cases h3 : 58 ∈ u
      · obtain ⟨x, y, rfl, h4⟩ := List.eq_append_cons_of_mem h3
        exact ⟨_, _, _, .pass h2 h4⟩
      · exact ⟨_, _, _, .user h2 h3⟩

theorem part_at (c : Nat) (a b : T) (h : c ∉ a) : TextLibs.Url.part c (a ++ c :: b) = (a, some b) := by
  induction a with
  | nil => simp [TextLibs.Url.part]
  | cons x a ih =>
    have h1 : ¬x = c := fun e => h (by simp [e]); have h2 : c ∉ a := fun e => h (by simp [e])
    simp [TextLibs.Url.part, h1, ih h2]
theorem part_no (c : Nat) (a : T) (h : c ∉ a) : TextLibs.Url.part c a = (a, none) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have h1 : ¬x = c := fun e => h (by simp [e]); have h2 : c ∉ a := fun e => h (by simp [e])
    simp [TextLibs.Url.part, h1, ih h2]
theorem rpart_no (c : Nat) (a : T) (h : c ∉ a) : TextLibs.Url.rpart c a = (none, a) := by
  unfold TextLibs.Url.rpart; rw [part_no c a.reverse (by simpa using h)]; simp

/-- The last lines of the body -/
def lastLines (scheme : Option T) (authority : T) : Except V Four :=
  match TextLibs.Url.splituser authority with
  | (some u, hostport) => let (user, pw) := TextLibs.Url.splitpasswd u; .ok (scheme, some user, pw, hostport)
  | (none, hostport) => .ok (scheme, none, none, hostport)
theorem lastLines_is {a h : T} {u p : Option T} (scheme : Option T) (ha : Auth a u p h) : lastLines scheme a = .ok (scheme, u, p, h) := by
  cases ha with
  | host h1 => simp only [lastLines, TextLibs.Url.splituser, rpart_no 64 _ h1]
  | user h1 h2 => simp only [lastLines, TextLibs.Url.splituser, TextLibs.Url.rpart_of 64 _ _ h1, TextLibs.Url.splitpasswd, part_no 58 _ h2]
  | @pass u p h h1 h2 =>
    simp only [lastLines, TextLibs.Url.splituser, TextLibs.Url.rpart_of 64 _ _ h1, TextLibs.Url.splitpasswd, part_at 58 _ _ h2]

theorem splittype_url {t s r l : T} (h : Url t s r) (hl : UnicodeObj.unicodeLower s = .ok l) : TextLibs.Url.splittype t = .ok (some l, r) := by
  obtain ⟨rfl, h1, h2⟩ := h
  have h3 : (s ++ 58 :: r).takeWhile (fun c => c != 47 && c != 58) = s :=
    (Wo.dropW_split (fun c => c != 47 && c != 58) s (58 :: r) (fun c hc => by have := h2 c hc; simp [this]) (by simp)).2
  have h4 : s.isEmpty = false := by cases s <;> simp_all
  have h5 : (s ++ 58 :: r).drop (s.length + 1) = r := by simp [List.drop_append]
  unfold TextLibs.Url.splittype
  simp only [h3, h4, List.drop_left, List.take, Bool.not_false, Bool.true_and, beq_self_eq_true, if_true, hl, h5]; rfl
theorem splittype_none {t : T} (h : ∀ s r, ¬Url t s r) : TextLibs.Url.splittype t = .ok (none, t) := by
  unfold TextLibs.Url.splittype
  dsimp only
  rw [if_neg]
  intro hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨h1, h2⟩ := hc
  refine h (t.takeWhile fun c => c != 47 && c != 58) ((t.dropWhile fun c => c != 47 && c != 58).drop 1) ⟨?_, ⟨(by intro h; rw [h] at h1; cases h1), fun c hc => by simpa using Wo.takeW_all _ t c hc⟩⟩
  rw [TextLibs.Url.drop_takeWhile] at h2
  conv => lhs; rw [← List.takeWhile_append_dropWhile (p := fun c => c != 47 && c != 58) (l := t)]
  congr 1
  cases hd : t.dropWhile (fun c => c != 47 && c != 58) with
  | nil => rw [hd] at h2; cases h2
  | cons c d => rw [hd] at h2; simp at h2; simp [h2]

theorem findFrom_at {c i : Nat} {t a b : T} (h : t.drop i = a ++ c :: b) (ha : c ∉ a) : findFrom c i t = some (i + a.length) := by
  unfold findFrom
  rw [h, if_pos (by simp), (Wo.dropW_split (· ≠ c) a (c :: b) (fun d hd => by simp; rintro rfl; exact ha hd) (by simp)).2]
theorem findFrom_no {c i : Nat} {t : T} (h : c ∉ t.drop i) : findFrom c i t = none := if_neg h

/-- The authority that the body cuts out -/
def cutAuth (r : T) : T :=
  match (if 64 ∈ r then findFrom 47 ((findFrom 64 0 r).getD 0) r else findFrom 47 2 r) with
  | none => r.drop 2 | some e => (r.take e).drop 2
theorem cutAuth_is {x a : T} (h : Upto x a) : cutAuth (47 :: 47 :: x) = a := by
  obtain ⟨b, rfl, h1, h2⟩ := h
  have fin : ∀ i, (∀ b', b = 47 :: b' → i = some (2 + a.length)) → (b = [] → i = none) →
      (match (i : Option Nat) with | none => (47 :: 47 :: (a ++ b)).drop 2 | some e => ((47 :: 47 :: (a ++ b)).take e).drop 2) = a := by
    intro i h3 h4
    rcases h1 with h1 | h1
    · subst h1; rw [h4 rfl]; simp
    · cases b with
      | nil => cases h1
      | cons c b => simp at h1; subst h1; rw [h3 b rfl]; simp [Nat.add_comm 2]
  unfold cutAuth
  rcases h2 with ⟨h2, h3⟩ | ⟨p, q, rfl, h3, h4⟩
  · rw [if_neg (by simpa using h2)]
    refine fin _ (fun b' hb => ?_) (fun hb => ?_)
    · subst hb; exact findFrom_at (b := b') (by simp) h3
    · subst hb; exact findFrom_no (by simpa using h3)
  · have hf : findFrom 64 0 (47 :: 47 :: (p ++ 64 :: q ++ b)) = some (0 + (47 :: 47 :: p).length) :=
      findFrom_at (a := 47 :: 47 :: p) (b := q ++ b) (by simp) (by simpa using h3)
    rw [if_pos (by simp), hf]
    simp only [Option.getD_some]
    have hd : (47 :: 47 :: (p ++ 64 :: q ++ b)).drop (0 + (47 :: 47 :: p).length) = 64 :: q ++ b := by
      have : (47 :: 47 :: (p ++ 64 :: q ++ b) : T) = (47 :: 47 :: p) ++ (64 :: q ++ b) := by simp
      rw [this, Nat.zero_add, List.drop_left]
    refine fin _ (fun b' hb => ?_) (fun hb => ?_)
    · subst hb; rw [findFrom_at (a := 64 :: q) (b := b') (by rw [hd]) (by simpa using h4)]; simp; omega
    · subst hb; exact findFrom_no (by rw [hd]; simpa using h4)

theorem parse_is (proxy : T) (scheme : Option T) (r : T) (h : TextLibs.Url.splittype proxy = .ok (scheme, r)) :
    parseProxy proxy = if ¬(r.take 1 = [47]) then lastLines none proxy
      else if ¬(r.take 2 = [47, 47]) then .error (.exc "ValueError" [.str (cs "proxy URL with no authority: " ++ UnicodeObj.unicodeRepr proxy)])
      else lastLines scheme (cutAuth r) := by
  unfold parseProxy; rw [h]; dsimp only
  split
  · rfl
  · split <;> rfl

theorem parseProxy_spec : ParseProxySpec parseProxy := by
  intro proxy scheme r hs
  have h : TextLibs.Url.splittype proxy = .ok (scheme, r) := by
    rcases hs with ⟨s, h1, h2, h3⟩ | ⟨h1, rfl, rfl⟩
    · cases scheme with
      | none => exact absurd rfl h3
      | some l => exact splittype_url h1 h2
    · exact splittype_none h1
  rw [parse_is proxy scheme r h]
  refine ⟨fun u p h h1 h2 => ?_, fun x h1 h2 => ?_, fun x a u p h h1 h2 h3 => ?_⟩
  · rw [if_pos (by cases r <;> simp_all)]; exact lastLines_is _ h2
  · subst h1; rw [if_neg (by simp), if_pos (by cases x <;> simp_all)]
  · subst h1; rw [if_neg (by simp), if_neg (by simp), cutAuth_is h2]; exact lastLines_is _ h3

end PyLean.CoreLibs.ValMod.Uq
