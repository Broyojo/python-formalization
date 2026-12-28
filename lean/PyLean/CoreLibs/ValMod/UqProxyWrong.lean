import PyLean.CoreLibs.ValMod.UqProxy

/-! # Wrong bodies for `UqProxy.lean`, each refuted on actual texts; the closed statements -/

namespace PyLean.CoreLibs.ValMod.Uq.Wrong

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.CoreLibs.ValMod.Uq
open PyLean.TextLibs.Url (splitport splitOn)

theorem by_dec {p : Prop} {b c : Bool} (h : b = true ↔ p) (h2 : c = true ↔ p) (hd : b ≠ c) : False :=
  hd (by cases b <;> cases c <;> simp_all)

/-! `proxy_bypass_environment` -/
abbrev ByF := (T → T) → Rp.Dic → T → Option Rp.Dic → Bool
def noP (t : String) : Option Rp.Dic := some [(cs "no", cs t)]
/-- A suffix without the dot: `badexample.com` for `example.com`. -/
def beSuffix : ByF := fun lw env host p => match En.look (p.getD env) (cs "no") with
  | none => false
  | some no => no = [42] || (splitOn [44] no).any fun s => strip s ≠ [] && ends (lw ((strip s).dropWhile (· = 46))) (splitport (lw host)).1
/-- The items are not stripped. -/
def beStrip : ByF := fun lw env host p => match En.look (p.getD env) (cs "no") with
  | none => false
  | some no => no = [42] || bypLoop lw (lw host) (splitport (lw host)).1 ((splitOn [44] no).filter fun s => strip s = s)
/-- The port of the host is not cut off. -/
def bePort : ByF := fun lw env host p => match En.look (p.getD env) (cs "no") with
  | none => false
  | some no => no = [42] || bypLoop lw (lw host) (lw host) (splitOn [44] no)
/-- Only the first item. -/
def beFirst : ByF := fun lw env host p => match En.look (p.getD env) (cs "no") with
  | none => false
  | some no => no = [42] || bypLoop lw (lw host) (splitport (lw host)).1 ((splitOn [44] no).take 1)
theorem be_no (F : ByF) (host no : String) (h : F id [] (cs host) (noP no) ≠ bypassEnv id [] (cs host) (noP no)) : ¬BypassEnvSpec F :=
  fun hF => by_dec ((hF id [] (cs host)).1 _) ((bypassEnv_spec id [] (cs host)).1 _) h
theorem not_beSuffix : ¬BypassEnvSpec beSuffix := be_no _ "ab.c" "b.c" (by decide +kernel)
theorem not_beStrip : ¬BypassEnvSpec beStrip := be_no _ "b" "a, b" (by decide +kernel)
theorem not_bePort : ¬BypassEnvSpec bePort := be_no _ "b:80" "b" (by decide +kernel)
theorem not_beFirst : ¬BypassEnvSpec beFirst := be_no _ "b" "a,b" (by decide +kernel)

/-! `_proxy_bypass_winreg_override`: `fnmatch` is equality here -/
abbrev WiF := (T → T → Bool) → T → T → Bool
def wiPort : WiF := fun fm host o => winLoop fm host (splitOn [59] o)
/-- `<local>` for every host. -/
def wiLocal : WiF := fun fm host o => winreg fm host o || (splitOn [59] o).any fun s => strip s = cs "<local>"
def wiStrip : WiF := fun fm host o => winLoop fm (splitport host).1 ((splitOn [59] o).filter fun s => strip s = s)
/-- `return` at a `<local>` that does not hold. -/
def wiStop : WiF := fun fm host o => winLoop fm (splitport host).1 ((splitOn [59] o).takeWhile fun s => strip s ≠ cs "<local>" || !(splitport host).1.contains 46)
theorem wi_no (F : WiF) (host o : String) (h : F (· == ·) (cs host) (cs o) ≠ winreg (· == ·) (cs host) (cs o)) : ¬WinregSpec F :=
  fun hF => by_dec (hF _ _ _ _ ((noPort_iff _ _).2 rfl)) (winreg_spec _ _ _ _ ((noPort_iff _ _).2 rfl)) h
theorem not_wiPort : ¬WinregSpec wiPort := wi_no _ "b:80" "b" (by decide +kernel)
theorem not_wiLocal : ¬WinregSpec wiLocal := wi_no _ "a.b" "<local>" (by decide +kernel)
theorem not_wiStrip : ¬WinregSpec wiStrip := wi_no _ "b" "a; b" (by decide +kernel)
theorem not_wiStop : ¬WinregSpec wiStop := wi_no _ "a.b" "<local>;a.b" (by decide +kernel)

/-! `proxy_bypass`, `getproxies` -/
abbrev BmF := (T → T) → Rp.Dic → (T → Except Nat Bool) → T → Except (V ⊕ Nat) Bool
abbrev PmF := (T → T) → Rp.Dic → Except Nat Rp.Dic → Except (V ⊕ Nat) Rp.Dic
def toB (r : Except (V ⊕ Nat) Bool) : Option Bool := r.toOption
/-- The system is asked too if the environment says no. -/
def bmOr : BmF := fun lw E sys h => match bypassMac lw E sys h with | .ok false => (sys h).mapError .inr | r => r
/-- The system is asked if there is no `no_proxy`. -/
def bmNo : BmF := fun lw E sys h => match En.envF lw E with
  | .ok d => if (En.look d (cs "no")).isSome then bypassMac lw E sys h else (sys h).mapError .inr
  | .error e => .error (.inl e)
def bmEnv : BmF := fun lw E _ h => bypassMac lw E (fun _ => .ok false) h
/-- Both dicts together. -/
def pmBoth : PmF := fun lw E m => match proxiesMac lw E m, m with | .ok d, .ok e => .ok (d ++ e) | r, _ => r
def pmSys : PmF := fun lw E m => match m with | .ok (p :: d) => .ok (p :: d) | _ => proxiesMac lw E m
def pmEmpty : PmF := fun lw E _ => proxiesMac lw E (.ok [])

def E1 : Rp.Dic := [(cs "a_proxy", cs "x")]
theorem lastE1 : EnvProxy id E1 (cs "a") (cs "x") :=
  ⟨by decide, .inl ⟨[], _, [], rfl, ⟨cs "a", by decide +kernel, rfl⟩, by simp⟩⟩
theorem noE1 (k v : T) (h : EnvProxy id E1 k v) : k = cs "a" := by
  obtain ⟨d, h1, _, h3⟩ := En.envLaw_proven id E1 rfl (by decide)
  have : En.envF id E1 = .ok [(cs "a", cs "x")] := by rfl
  rw [this] at h1; injection h1 with h1; subst h1
  have := (h3 k v).2 h
  simp at this; exact this.1
theorem bm_no (F : BmF) (G : PmF) (h : toB (F id E1 (fun _ => .ok true) []) ≠ some false) : ¬MacSpec F G := fun hF => by
  obtain ⟨⟨b, h1, h2⟩, _⟩ := (hF id E1 (fun _ => .ok true) (.ok []) [] rfl (by decide)).1 ⟨_, _, lastE1⟩
  rw [h1] at h
  cases b with
  | false => exact h rfl
  | true => obtain ⟨no, h3, _⟩ := h2.1 rfl; exact absurd (noE1 _ _ h3) (by decide)
theorem not_bmOr (G) : ¬MacSpec bmOr G := bm_no _ _ (by decide +kernel)
theorem not_bmNo (G) : ¬MacSpec bmNo G := bm_no _ _ (by decide +kernel)
theorem noE0 (k v : T) : ¬EnvProxy id [] k v := by
  rintro ⟨_, ⟨a, _, b, h, _⟩ | ⟨_, _, a, _, b, h, _⟩⟩ <;> simp at h
theorem not_bmEnv (G) : ¬MacSpec bmEnv G := fun hF => by
  have := ((hF id [] (fun _ => .ok true) (.ok []) [] rfl (by decide)).2 noE0).1 true rfl
  exact absurd (congrArg toB this) (by decide +kernel)
def names (r : Except (V ⊕ Nat) Rp.Dic) : List T := (r.toOption.getD []).map Prod.fst
theorem pm_no (F : BmF) (G : PmF) (h : cs "b" ∈ names (G id E1 (.ok [(cs "b", cs "y")]))) : ¬MacSpec F G := fun hF => by
  obtain ⟨_, d, h1, _, h3⟩ := (hF id E1 (fun _ => .ok true) (.ok [(cs "b", cs "y")]) [] rfl (by decide)).1 ⟨_, _, lastE1⟩
  rw [h1] at h
  obtain ⟨p, h4, h5⟩ := List.mem_map.1 h
  have := noE1 _ _ ((h3 p.1 p.2).1 h4)
  rw [h5] at this; exact absurd this (by decide)
theorem not_pmBoth (F) : ¬MacSpec F pmBoth := pm_no _ _ (by decide +kernel)
theorem not_pmSys (F) : ¬MacSpec F pmSys := pm_no _ _ (by decide +kernel)
theorem not_pmEmpty (F) : ¬MacSpec F pmEmpty := fun hF => by
  have := ((hF id [] (fun _ => .ok true) (.ok [(cs "b", cs "y")]) [] rfl (by decide)).2 noE0).2.2.1 _ rfl
  exact absurd (congrArg names this) (by decide +kernel)

/-! `_is_local_authority` -/
abbrev LoF := Option T → (T → Option T) → List T → T → Bool → Bool
def loAlways : LoF := fun h a n t _ => isLocal h a n t true
/-- The empty authority is refused. -/
def loEmpty : LoF := fun h a n t r => t ≠ [] && isLocal h a n t r
/-- The name itself is looked for among the addresses. -/
def loName : LoF := fun h _ n t r => isLocal h some n t r
theorem lo_no (F : LoF) (h : Option T) (a : T → Option T) (n : List T) (t : T) (r : Bool) (hd : F h a n t r ≠ isLocal h a n t r) : ¬IsLocalSpec F :=
  fun hF => by_dec (hF h a n t r) (isLocal_spec h a n t r) hd
theorem not_loAlways : ¬IsLocalSpec loAlways := lo_no _ none some [[1]] [1] false (by decide +kernel)
theorem not_loEmpty : ¬IsLocalSpec loEmpty := lo_no _ none some [] [] false (by decide +kernel)
theorem not_loName : ¬IsLocalSpec loName := lo_no _ none (fun _ => some [1]) [[1]] [2] true (by decide +kernel)

/-! `_parse_proxy` -/
abbrev PpF := T → Except V Four
def four (r : Except V Four) : Option Four := r.toOption
/-- The authority ends at the first slash, also if that is in the password. -/
def ppSlash : PpF := fun t => match TextLibs.Url.splittype t with
  | .ok (s, r) => if r.take 2 = [47, 47] then lastLines s ((r.drop 2).takeWhile (· ≠ 47)) else parseProxy t
  | _ => parseProxy t
/-- The scheme is kept for an authority `host:port`. -/
def ppScheme : PpF := fun t => match TextLibs.Url.splittype t, parseProxy t with
  | .ok (s, _), .ok (_, r) => .ok (s, r)
  | _, r => r
/-- The user ends at the last colon. -/
def ppColon : PpF := fun t => match parseProxy t with
  | .ok (s, some u, some p, h) => match TextLibs.Url.rpart 58 (u ++ 58 :: p) with | (some a, b) => .ok (s, some a, some b, h) | _ => .ok (s, some u, some p, h)
  | r => r
/-- The user is cut at the first `@`. -/
def ppAt : PpF := fun t => match parseProxy t with
  | .ok (s, some u, p, h) => if 64 ∈ u then .ok (s, some (u.takeWhile (· ≠ 64)), p, h) else .ok (s, some u, p, h)
  | r => r
theorem not_ppSlash : ¬ParseProxySpec ppSlash := fun h => by
  have := (h (cs "a://u:p/q@h") (some (cs "a")) (cs "//u:p/q@h") (.inl ⟨cs "a", ⟨by decide +kernel, by decide, by decide⟩, by rfl, by simp⟩)).2.2
    (cs "u:p/q@h") (cs "u:p/q@h") _ _ _ (by decide +kernel) ⟨[], by simp, .inl rfl, .inr ⟨cs "u:p/q", cs "h", by decide +kernel, by decide, by decide⟩⟩
    (.pass (u := cs "u") (p := cs "p/q") (h := cs "h") (by decide) (by decide))
  exact absurd (congrArg four this) (by decide +kernel)
theorem not_ppScheme : ¬ParseProxySpec ppScheme := fun h => by
  have := (h (cs "h:80") (some (cs "h")) (cs "80") (.inl ⟨cs "h", ⟨by decide +kernel, by decide, by decide⟩, by rfl, by simp⟩)).1 _ _ _ (by decide)
    (.host (h := cs "h:80") (by decide))
  exact absurd (congrArg four this) (by decide +kernel)
theorem not_ppColon : ¬ParseProxySpec ppColon := fun h => by
  have := (h (cs "u:p:q@h") (some (cs "u")) (cs "p:q@h") (.inl ⟨cs "u", ⟨by decide +kernel, by decide, by decide⟩, by rfl, by simp⟩)).1 _ _ _ (by decide)
    (.pass (u := cs "u") (p := cs "p:q") (h := cs "h") (by decide) (by decide))
  exact absurd (congrArg four this) (by decide +kernel)
theorem not_ppAt : ¬ParseProxySpec ppAt := fun h => by
  have := (h (cs "/u@v@h") none (cs "/u@v@h") (.inr ⟨fun s r h => ?_, rfl, rfl⟩))
  · have h1 := (h (cs "u@v@h") none (cs "u@v@h") (.inr ⟨fun s r h => absurd (h.1 ▸ (by simp : (58 : Nat) ∈ s ++ 58 :: r)) (by decide), rfl, rfl⟩)).1 _ _ _ (by decide)
      (.user (u := cs "u@v") (h := cs "h") (by decide) (by decide))
    exact absurd (congrArg four h1) (by decide +kernel)
  · exact absurd (h.1 ▸ (by simp : (58 : Nat) ∈ s ++ 58 :: r)) (by decide)

end PyLean.CoreLibs.ValMod.Uq.Wrong

namespace PyLean.CoreLibs.ValMod.Uq

def BypassEnvValues : Prop := BypassEnvSpec bypassEnv
theorem bypassEnvValues : BypassEnvValues := bypassEnv_spec
def WinregValues : Prop := WinregSpec winreg
theorem winregValues : WinregValues := winreg_spec
def MacValues : Prop := ∀ X : Type, MacSpec (X := X) bypassMac proxiesMac
theorem macValues : MacValues := fun _ => mac_spec
def IsLocalValues : Prop := IsLocalSpec isLocal
theorem isLocalValues : IsLocalValues := isLocal_spec
def ParseProxyValues : Prop := ParseProxySpec parseProxy ∧ ∀ a, ∃ u p h, Auth a u p h
theorem parseProxyValues : ParseProxyValues := ⟨parseProxy_spec, auth_total⟩

end PyLean.CoreLibs.ValMod.Uq
