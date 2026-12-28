import PyLean.CoreLibs.ValMod.Policy
import PyLean.CoreLibs.ValMod.RequestWrong

/-! The statement about the answers of DefaultCookiePolicy, and wrong functions -/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs pure_run)

/-- For all arguments with `pre`, the function gives True just if `Q`, else False; it raises nothing and sets no attribute. -/
def Answers {I : Type} (pre Q : I → Prop) (f : I → M1) : Prop := ∀ i, pre i → ∃ b, Gives (f i) (.bool b) ∧ (b = true ↔ Q i)
theorem answers_of {I : Type} {pre Q : I → Prop} [DecidablePred Q] {f : I → M1} (h : ∀ i, pre i → Gives (f i) (.bool (decide (Q i)))) : Answers pre Q f :=
  fun i hi => ⟨_, h i hi, decide_eq_true_iff⟩
theorem answers_no {I : Type} {pre Q : I → Prop} (g : I → Bool) (i : I) (hi : pre i) (h : (g i = true ∧ ¬Q i) ∨ (g i = false ∧ Q i)) : ¬Answers pre Q fun i => pure (.bool (g i)) := by
  intro hl
  obtain ⟨b, h1, h2⟩ := hl i hi
  obtain ⟨c, h1⟩ := h1 ⟨[], []⟩
  have e : g i = b := by have := congrArg (fun r : R St => match r.1 with | .ok (.bool b) => some b | _ => none) h1; simpa [pure_run] using this
  rw [e] at h
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact h4 (h2.1 h3)
  · rw [h2.2 h4] at h3; cases h3

/-- The settings, a cookie, a request and its attribute `unverifiable` -/
abbrev Ask := Pol × Ck × Req × Bool
def ver (a : Ask) : Int := a.2.1.version.getD 0
def allowedOnly (p : Pol) (d : T) : Prop := ∀ l, p.allowed = some l → ∃ b ∈ l, UserMatches (lower d) (lower b)
section
variable (nf : T → T) (ip : T → Option Bool)
def args (f : V × V × V → M1) (a : Ask) : M1 := f (a.1.v, a.2.1.v, reqV a.2.2.1 a.2.2.2)
/-- The cookie has a version, and the URL is one whose host urllib.parse accepts. -/
def Good (a : Ask) : Prop := a.2.1.version ≠ none ∧ refused nf ip a.2.2.1.url = none
/-- and the path of the URL has no surrogates. -/
def Good2 (a : Ask) : Prop := Good nf ip a ∧ Clean (pathOf a.2.2.1.url)
theorem ver_eq {a : Ask} (h : a.2.1.version ≠ none) : a.2.1.version = some (ver a) := by
  unfold ver; cases h2 : a.2.1.version <;> simp_all

abbrev BlockedLaw (f : Pol × T → M1) := Answers (fun _ => True) (fun a => ∃ b ∈ a.1.blocked, UserMatches (lower a.2) (lower b)) f
abbrev NotAllowedLaw (f : Pol × T → M1) := Answers (fun _ => True) (fun a => ¬allowedOnly a.1 a.2) f
abbrev SetVersionLaw (f : Ask → M1) := Answers (fun _ => True) (fun a => VersionOk a.1 a.2.1.version) f
abbrev ReturnVersionLaw (f : Ask → M1) := Answers (fun a => a.2.1.version ≠ none) (fun a => VersionOk a.1 a.2.1.version) f
abbrev VerifLaw (f : Ask → M1) := Answers (Good nf ip) (fun a => VerifOk a.1 (ver a) a.2.2.2 (thirdOf a.2.2.1)) f
abbrev NameLaw (f : Ask → M1) := Answers (fun a => a.2.1.version ≠ none) (fun a => NameOk a.1 (ver a) a.2.1.name) f
abbrev SetPathLaw (f : Ask → M1) := Answers (Good2 nf ip) (fun a => a.2.1.pathSpec = true → (0 < ver a ∨ (ver a = 0 ∧ a.1.nsPath = true)) → PathMatch (reqPath a.2.2.1) a.2.1.path) f
abbrev ReturnPathLaw (f : T × Req × Bool → M1) := Answers (fun a => refused nf ip a.2.1.url = none ∧ Clean (pathOf a.2.1.url)) (fun a => PathMatch (reqPath a.2.1) a.1) f
/-- The ports of a text such as "80,8000" are the items of the list whose join it is. A port that is None is not specified: `Cookie.__init__` (cookiejar.py:778-779) refuses any other. -/
abbrev SetPortLaw (f : Ask → M1) := Answers (fun a => a.2.1.port = none → a.2.1.portSpec = false) (fun a => a.2.1.portSpec = true → ∃ l, a.2.1.port = some (TextLibs.Url.joinWith [44] l) ∧ (∀ x ∈ l, 44 ∉ x) ∧ Reached (wantPort a.2.2.1) l) f
abbrev ReturnPortLaw (f : Ask → M1) := Answers (fun _ => True) (fun a => ∀ t, a.2.1.port = some t → t ≠ [] → Field 44 (wantPort a.2.2.1) t) f
abbrev ReturnDomainLaw (f : Ask → M1) := Answers (Good nf ip) (fun a => DomainOk a.1 a.2.1 (ver a) (effHost a.2.2.1)) f
abbrev DomainReturnLaw (f : (Pol × T × Req × Bool) → M1) := Answers (fun a => refused nf ip a.2.2.1.url = none) (fun a => DomainReturn a.1 a.2.1 (hostOf a.2.2.1) (effHost a.2.2.1)) f
end
/-- The bound of a loop: more than the items that it can see -/
def big (p : Pol) : Nat := p.blocked.length + (p.allowed.getD []).length + 1
def bigP (a : Ask) : Nat := (a.2.1.port.getD []).length + 2
def PolicyValues : Prop := ∀ (nf : T → T) (ip : T → Option Bool),
  BlockedLaw (fun a => dpIsBlocked (Wpol nf ip) (big a.1) (a.1.v, .str a.2)) ∧ NotAllowedLaw (fun a => dpIsNotAllowed (Wpol nf ip) (big a.1) (a.1.v, .str a.2)) ∧
  SetVersionLaw (args (dpSetOkVersion (Wpol nf ip))) ∧ ReturnVersionLaw (args (dpReturnOkVersion (Wpol nf ip))) ∧
  VerifLaw nf ip (args (dpSetOkVerif (Wpol nf ip))) ∧ VerifLaw nf ip (args (dpReturnOkVerif (Wpol nf ip))) ∧ NameLaw (args (dpSetOkName (Wpol nf ip))) ∧
  SetPathLaw nf ip (args (dpSetOkPath (Wpo2 nf ip 0))) ∧ ReturnPathLaw nf ip (fun a => dpPathReturnOk (Wpol nf ip) (.none, .str a.1, reqV a.2.1 a.2.2)) ∧
  SetPortLaw (fun a => args (dpSetOkPort (Wpol nf ip) (bigP a)) a) ∧ ReturnPortLaw (fun a => args (dpReturnOkPort (Wpol nf ip) (bigP a)) a) ∧
  ReturnDomainLaw nf ip (args (dpReturnOkDomain (Wpol nf ip))) ∧ DomainReturnLaw nf ip (fun a => dpDomainReturnOk (Wpo2 nf ip (big a.1)) (a.1.v, .str a.2.1, reqV a.2.2.1 a.2.2.2))
theorem policyValues_proven : PolicyValues := fun nf ip =>
  ⟨answers_of fun a _ => isBlocked_v nf ip a.1 a.2 _ (by unfold big; omega),
   fun a _ => ⟨_, isNotAllowed_v nf ip a.1 a.2 _ (by intro l h; unfold big; rw [h]; simp; omega), by
     rw [decide_eq_true_iff]; unfold allowedOnly
     refine ⟨fun ⟨l, hl, hn⟩ h => (h l hl).elim fun b hb => hn b hb.1 hb.2, fun h => Classical.byContradiction fun h2 => h fun l hl => Classical.byContradiction fun h3 => h2 ⟨l, hl, fun b hb hu => h3 ⟨b, hb, hu⟩⟩⟩⟩,
   answers_of fun a _ => setOkVersion_v nf ip a.1 a.2.1 _, answers_of fun a h => returnOkVersion_v nf ip a.1 a.2.1 _ _ (ver_eq h),
   answers_of fun a h => setOkVerif_v nf ip a.1 a.2.1 a.2.2.1 a.2.2.2 _ (ver_eq h.1) h.2, answers_of fun a h => returnOkVerif_v nf ip a.1 a.2.1 a.2.2.1 a.2.2.2 _ (ver_eq h.1) h.2,
   answers_of fun a h => setOkName_v nf ip a.1 a.2.1 _ _ (ver_eq h),
   answers_of fun a h => setOkPath_v nf ip 0 a.1 a.2.1 a.2.2.1 a.2.2.2 _ (ver_eq h.1.1) h.1.2 h.2,
   answers_of fun a h => pathReturnOk_v nf ip _ a.1 a.2.1 a.2.2 h.1 h.2,
   fun a h => by
     cases ht : a.2.1.port with
     | none => exact ⟨true, setOkPort_none nf ip _ _ _ _ (h ht), by simp [h ht]⟩
     | some t =>
       obtain ⟨b, h1, h2⟩ := setOkPort_v nf ip a.1.v a.2.1 a.2.2.1 a.2.2.2 (bigP a) t ht (by unfold bigP; rw [ht]; simp)
       refine ⟨b, h1, h2.trans ?_⟩
       simp only [ht, Option.some.injEq],
   answers_of fun a _ => returnOkPort_v nf ip _ a.2.1 a.2.2.1 a.2.2.2 _ (by unfold bigP; omega),
   fun a h => returnOkDomain_v nf ip a.1 a.2.1 a.2.2.1 a.2.2.2 _ (ver_eq h.1) h.2,
   fun a h => domainReturnOk_v nf ip _ a.1 a.2.1 a.2.2.1 a.2.2.2 h (by unfold big; omega) (by intro l hl; unfold big; rw [hl]; simp; omega)⟩

/-! ### Wrong functions -/

def p0 : Pol := ⟨true, true, true, true, true, true, 2, [cs ".ads.com"], some [cs ".ok.org"]⟩
def c0 : Ck := ⟨some 0, cs "n", cs "v", some (cs "80,8080"), true, cs ".ok.org", false, cs "/a", true⟩
def r0 : Req := rq "http://www.ok.org/ab" "www.ok.org" "www.ok.org" none
def quest (v : Int) (r : Req := r0) (p : Pol := p0) (c : Ck := c0) (u : Bool := true) : Ask := (p, { c with version := some v }, r, u)

/-- Without the dot: equal texts only; any end of a text; the first of the list only -/
theorem blocked_w1 : ¬BlockedLaw fun a => pure (.bool (a.1.blocked.any fun b => lower b == lower a.2)) := answers_no _ (p0, cs "x.ads.com") trivial (.inr ⟨by decide, cs ".ads.com", by decide, by decide⟩)
theorem blocked_w2 : ¬BlockedLaw fun a => pure (.bool (a.1.blocked.any fun b => (lower b).isSuffixOf (lower a.2))) := answers_no _ ({ p0 with blocked := [cs "ads.com"] }, cs "xads.com") trivial (.inl ⟨by decide, by decide⟩)
theorem blocked_w3 : ¬BlockedLaw fun a => pure (.bool ((a.1.blocked.take 1).any fun b => decide (UserMatches (lower a.2) (lower b)))) := answers_no _ ({ p0 with blocked := [cs "a", cs "b"] }, cs "b") trivial (.inr ⟨by decide, by decide⟩)
/-- True without a list; False for an empty list; True if one of the list does not match -/
theorem notAllowed_w1 : ¬NotAllowedLaw fun a => pure (.bool (!(a.1.allowed.getD []).any fun b => decide (UserMatches (lower a.2) (lower b)))) :=
  answers_no _ ({ p0 with allowed := none }, cs "b") trivial (.inl ⟨by decide, fun h => h fun l hl => by cases hl⟩)
theorem notAllowed_w2 : ¬NotAllowedLaw fun a => pure (.bool (match a.1.allowed with | some (b :: l) => !(b :: l).any fun b => decide (UserMatches (lower a.2) (lower b)) | _ => false)) :=
  answers_no _ ({ p0 with allowed := some [] }, cs "b") trivial (.inr ⟨by decide, fun h => by obtain ⟨b, hb, _⟩ := h [] rfl; cases hb⟩)
theorem notAllowed_w3 : ¬NotAllowedLaw fun a => pure (.bool (match a.1.allowed with | some l => !l.all fun b => decide (UserMatches (lower a.2) (lower b)) | _ => false)) :=
  answers_no _ ({ p0 with allowed := some [cs "a", cs "b"] }, cs "b") trivial (.inl ⟨by decide, fun h => h fun l hl => by cases hl; exact ⟨cs "b", by decide, by decide⟩⟩)
/-- A version that is no number is taken for 0; the two switches are exchanged; a negative one is taken for 0 -/
theorem setVersion_w1 : ¬SetVersionLaw fun a => pure (.bool (if a.2.1.version.getD 0 = 0 then a.1.netscape else a.1.rfc2965)) := answers_no _ (p0, { c0 with version := none }, r0, true) trivial (.inl ⟨by decide, by decide⟩)
theorem setVersion_w2 : ¬SetVersionLaw fun a => pure (.bool (match a.2.1.version with | none => false | some n => if n = 0 then a.1.rfc2965 else decide (0 < n) && a.1.netscape)) := answers_no _ (quest 0 (p := { p0 with rfc2965 := false })) trivial (.inr ⟨by decide, by decide⟩)
theorem setVersion_w3 : ¬SetVersionLaw fun a => pure (.bool (match a.2.1.version with | none => false | some n => if 0 < n then a.1.rfc2965 else a.1.netscape)) := answers_no _ (quest (-1)) trivial (.inl ⟨by decide, by decide⟩)
theorem returnVersion_w1 : ¬ReturnVersionLaw fun a => pure (.bool (if ver a = 1 then a.1.rfc2965 else decide (ver a = 0) && a.1.netscape)) := answers_no _ (quest 2) (by decide) (.inr ⟨by decide, by decide⟩)
theorem returnVersion_w2 : ¬ReturnVersionLaw fun a => pure (.bool (if ver a = 0 then a.1.rfc2965 else decide (0 < ver a) && a.1.netscape)) := answers_no _ (quest 0 (p := { p0 with rfc2965 := false })) (by decide) (.inr ⟨by decide, by decide⟩)
theorem returnVersion_w3 : ¬ReturnVersionLaw fun a => pure (.bool (if 0 < ver a then a.1.rfc2965 else a.1.netscape)) := answers_no _ (quest (-1)) (by decide) (.inl ⟨by decide, by decide⟩)
/-- A request to a third party -/
def r3 : Req := rq "http://www.ok.org/" "www.ok.org" "www.else.net" none
/-- For all versions the switch of RFC 2965; `unverifiable` is not looked at; the third party is not looked at. The same three serve the two functions, whose statement is the same. -/
theorem verif_w1 : ¬VerifLaw nf0 ip0 fun a => pure (.bool (!(a.2.2.2 && thirdOf a.2.2.1 && a.1.rfcUnverifiable))) := answers_no _ (quest 0 r3 { p0 with nsUnverifiable := false }) ⟨by decide, by decide⟩ (.inr ⟨by decide, by decide⟩)
theorem verif_w2 : ¬VerifLaw nf0 ip0 fun a => pure (.bool (!(thirdOf a.2.2.1 && if ver a = 0 then a.1.nsUnverifiable else a.1.rfcUnverifiable))) := answers_no _ (quest 0 r3 (u := false)) ⟨by decide, by decide⟩ (.inr ⟨by decide, by decide⟩)
theorem verif_w3 : ¬VerifLaw nf0 ip0 fun a => pure (.bool (!(a.2.2.2 && if ver a = 0 then a.1.nsUnverifiable else a.1.rfcUnverifiable))) := answers_no _ (quest 0) ⟨by decide, by decide⟩ (.inr ⟨by decide, by decide⟩)
/-- For all versions; a `$` anywhere; whatever the switch is -/
theorem name_w1 : ¬NameLaw fun a => pure (.bool (!(a.1.dollar && decide (a.2.1.name.head? = some 36)))) := answers_no _ (quest 1 (c := { c0 with name := cs "$n" })) (by decide) (.inr ⟨by decide, by decide⟩)
theorem name_w2 : ¬NameLaw fun a => pure (.bool (!(decide (ver a = 0) && a.1.dollar && a.2.1.name.contains 36))) := answers_no _ (quest 0 (c := { c0 with name := cs "n$" })) (by decide) (.inr ⟨by decide, by decide⟩)
theorem name_w3 : ¬NameLaw fun a => pure (.bool (!(decide (ver a = 0) && decide (a.2.1.name.head? = some 36)))) := answers_no _ (quest 0 (p := { p0 with dollar := false }) (c := { c0 with name := cs "$n" })) (by decide) (.inr ⟨by decide, by decide⟩)
/-- A prefix is enough, "/a" for "/ab"; for a Netscape cookie whatever the switch is; also if the path is not specified -/
theorem setPath_w1 : ¬SetPathLaw nf0 ip0 fun a => pure (.bool (!(a.2.1.pathSpec && (decide (0 < ver a) || (decide (ver a = 0) && a.1.nsPath)) && !a.2.1.path.isPrefixOf (reqPath a.2.2.1)))) := answers_no _ (quest 0) ⟨⟨by decide, by decide⟩, clean_of (by decide)⟩ (.inl ⟨by decide, by decide⟩)
theorem setPath_w2 : ¬SetPathLaw nf0 ip0 fun a => pure (.bool (!(a.2.1.pathSpec && !decide (PathMatch (reqPath a.2.2.1) a.2.1.path)))) := answers_no _ (quest 0 (p := { p0 with nsPath := false })) ⟨⟨by decide, by decide⟩, clean_of (by decide)⟩ (.inr ⟨by decide, by decide⟩)
theorem setPath_w3 : ¬SetPathLaw nf0 ip0 fun a => pure (.bool (!((decide (0 < ver a) || (decide (ver a = 0) && a.1.nsPath)) && !decide (PathMatch (reqPath a.2.2.1) a.2.1.path)))) := answers_no _ (quest 0 (c := { c0 with pathSpec := false })) ⟨⟨by decide, by decide⟩, clean_of (by decide)⟩ (.inr ⟨by decide, by decide⟩)
/-- A prefix is enough; equal paths only; only a path that ends with a slash is a prefix -/
theorem returnPath_w1 : ¬ReturnPathLaw nf0 ip0 fun a => pure (.bool (a.1.isPrefixOf (reqPath a.2.1))) := answers_no _ (cs "/a", r0, true) ⟨by decide, clean_of (by decide)⟩ (.inl ⟨by decide, by decide⟩)
theorem returnPath_w2 : ¬ReturnPathLaw nf0 ip0 fun a => pure (.bool (a.1 == reqPath a.2.1)) := answers_no _ (cs "/", r0, true) ⟨by decide, clean_of (by decide)⟩ (.inr ⟨by decide, by decide⟩)
theorem returnPath_w3 : ¬ReturnPathLaw nf0 ip0 fun a => pure (.bool (a.1 == reqPath a.2.1 || (a.1.getLast? == some 47 && a.1.isPrefixOf (reqPath a.2.1)))) := answers_no _ (cs "/a", rq "http://h/a/b" "h" "h" none, true) ⟨by decide, clean_of (by decide)⟩ (.inr ⟨by decide, by decide⟩)
theorem no_reach {t w : T} (h : ¬Reached w (TextLibs.Url.splitOn [44] t)) : ¬∃ l, some t = some (TextLibs.Url.joinWith [44] l) ∧ (∀ x ∈ l, 44 ∉ x) ∧ Reached w l := by
  rintro ⟨l, e, h1, h2⟩
  have : l ≠ [] := by rintro rfl; obtain ⟨a, b, e, _⟩ := h2; simp at e
  rw [(TextLibs.Url.splitOn_iff 44 t l).2 ⟨this, (Option.some.inj e).symm, h1⟩] at h
  exact h h2
def cp (t : String) : Ck := { c0 with port := some (cs t) }
/-- The text has the port somewhere; a port before it that is no number is passed over; the first port only -/
theorem setPort_w1 : ¬SetPortLaw fun a => pure (.bool (!a.2.1.portSpec || hasSub (wantPort a.2.2.1) (a.2.1.port.getD []))) := answers_no _ (quest 0 (c := cp "8080")) (by decide) (.inl ⟨by decide, fun h => no_reach (by
  rw [fields_eq, show fields 44 (cs "8080") = [cs "8080"] by decide, reached_cons]; rintro ⟨_, h | ⟨a, b, h, _⟩⟩
  · exact absurd h (by decide)
  · simp at h) (h rfl)⟩)
theorem setPort_w2 : ¬SetPortLaw fun a => pure (.bool (!a.2.1.portSpec || decide (Field 44 (wantPort a.2.2.1) (a.2.1.port.getD [])))) := answers_no _ (quest 0 (c := cp "x,80")) (by decide) (.inl ⟨by decide, fun h => no_reach (by
  rw [fields_eq, show fields 44 (cs "x,80") = [cs "x", cs "80"] by decide, reached_cons]; exact fun h => absurd h.1 (by decide)) (h rfl)⟩)
/-- A cookie without a port is refused. -/
theorem setPort_w4 : ¬SetPortLaw fun a => pure (.bool (match a.2.1.port with | none => false | some t => !a.2.1.portSpec || t.takeWhile (· ≠ 44) == wantPort a.2.2.1)) := answers_no _ (quest 0 (c := { c0 with port := none, portSpec := false })) (by decide) (.inr ⟨by decide, fun h => by cases h⟩)
theorem setPort_w3 : ¬SetPortLaw fun a => pure (.bool (!a.2.1.portSpec || (a.2.1.port.getD []).takeWhile (· ≠ 44) == wantPort a.2.2.1)) := answers_no _ (quest 0 (c := cp "8080,80")) (by decide) (.inr ⟨by decide, fun _ =>
  ⟨[cs "8080", cs "80"], by decide, by decide, [cs "8080"], [], rfl, by decide⟩⟩)
/-- The text has the port somewhere; also an empty text is a list without the port; the first port only -/
theorem returnPort_w1 : ¬ReturnPortLaw fun a => pure (.bool (match a.2.1.port with | some t => t == [] || hasSub (wantPort a.2.2.1) t | none => true)) := answers_no _ (quest 0 (c := cp "8080")) trivial (.inl ⟨by decide, fun h => absurd (h _ rfl (by decide)) (by decide)⟩)
theorem returnPort_w2 : ¬ReturnPortLaw fun a => pure (.bool (match a.2.1.port with | some t => decide (Field 44 (wantPort a.2.2.1) t) | none => true)) := answers_no _ (quest 0 (c := cp "")) trivial (.inr ⟨by decide, fun t ht hn => by cases ht; exact absurd rfl hn⟩)
theorem returnPort_w3 : ¬ReturnPortLaw fun a => pure (.bool (match a.2.1.port with | some t => t == [] || t.takeWhile (· ≠ 44) == wantPort a.2.2.1 | none => true)) := answers_no _ (quest 0 (c := cp "8080,80")) trivial (.inr ⟨by decide, fun t ht _ => by cases ht; decide⟩)
instance (p : Pol) (c : Ck) (n : Int) (t : T) : Decidable (DomainOk p c n t) := by unfold DomainOk; infer_instance
def cd (t : String) (s : Bool := true) : Ck := { c0 with domain := cs t, domainSpec := s }
/-- The end of the host without a dot; the flag of the host without a domain is not looked at; for RFC 2965 only the end -/
theorem returnDomain_w1 : ¬ReturnDomainLaw nf0 ip0 fun a => pure (.bool (decide (DomainOk a.1 { a.2.1 with domain := [] } (ver a) (effHost a.2.2.1)) || (decide (ver a = 0) && a.2.1.domain.isSuffixOf (effHost a.2.2.1)))) :=
  answers_no _ (quest 0 (c := cd "k.org")) ⟨by decide, by decide⟩ (.inl ⟨by decide, by decide⟩)
theorem returnDomain_w2 : ¬ReturnDomainLaw nf0 ip0 fun a => pure (.bool (decide (DomainOk a.1 { a.2.1 with domainSpec := true } (ver a) (effHost a.2.2.1)))) := answers_no _ (quest 0 (c := cd ".ok.org" false)) ⟨by decide, by decide⟩ (.inl ⟨by decide, by decide⟩)
theorem returnDomain_w3 : ¬ReturnDomainLaw nf0 ip0 fun a => pure (.bool (decide (DomainOk a.1 a.2.1 (ver a) (effHost a.2.2.1)) || (withDot a.2.1.domain).isSuffixOf (dot :: effHost a.2.2.1))) := answers_no _ (quest 1 (c := cd "ok.org")) ⟨by decide, by decide⟩ (.inl ⟨by decide, by decide⟩)
def q0 : Pol := { p0 with allowed := none }
theorem ret_yes {p : Pol} {d h er : T} (h0 : withDot d <:+ dotted h) (h1 : ∀ b ∈ p.blocked, ¬UserMatches (lower d) (lower b)) (h2 : p.allowed = none) : DomainReturn p d h er := ⟨.inl h0, h1, fun l hl => by rw [h2] at hl; cases hl⟩
/-- The end of the host without a dot; the list of blocked ones is not looked at; the domain with a dot at its start only -/
theorem domainReturn_w1 : ¬DomainReturnLaw nf0 ip0 fun a => pure (.bool (a.2.1.isSuffixOf (hostOf a.2.2.1))) := answers_no _ (q0, cs "k.org", r0, true) (by decide) (.inl ⟨by decide, fun h => absurd h.1 (by decide)⟩)
theorem domainReturn_w2 : ¬DomainReturnLaw nf0 ip0 fun a => pure (.bool ((withDot a.2.1).isSuffixOf (dotted (hostOf a.2.2.1)))) := answers_no _ (q0, cs ".ads.com", rq "http://x.ads.com/" "x.ads.com" "" none, true) (by decide) (.inl ⟨by decide, fun h => h.2.1 (cs ".ads.com") (by decide) (by decide)⟩)
theorem domainReturn_w3 : ¬DomainReturnLaw nf0 ip0 fun a => pure (.bool (a.2.1.isSuffixOf (hostOf a.2.2.1) && a.2.1.head? == some dot)) := answers_no _ (q0, cs "www.ok.org", r0, true) (by decide) (.inr ⟨by decide, ret_yes (by decide) (by decide) rfl⟩)
end PyLean.CoreLibs.ValMod
