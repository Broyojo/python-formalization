import PyLean.CoreLibs.ValMod.Request

/-! The statements about hosts, ports and paths of Lib/http/cookiejar.py on actual texts, and wrong functions for which they are false -/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs)

/-- A function of one text, of two texts, and of a request, for the wrong ones -/
def on1 (g : T → V) : V → M U V V := fun v => match v with | .str t => pure (g t) | _ => unmodelled
def on2 (g : T → T → V) : V × V → M U V V := fun v => match v with | (.str a, .str b) => pure (g a b) | _ => unmodelled

section
variable {U : Type}
def HdnLaw (f : V → M U V V) : Prop := ∀ s t, f (.str t) s = (.ok (.bool (decide (Hdn (fun t => decide (EndsNum 46 t)) t))), s)
def LiberalLaw (f : V → M U V V) : Prop := ∀ s t, f (.str t) s = (.ok (.bool (decide ¬EndsNum 46 t)), s)
def DomainLaw (f : V × V → M U V V) : Prop := ∀ s A B, f (.str A, .str B) s = (.ok (.bool (decide (Matches (fun t => decide (EndsNum 46 t)) (lower A) (lower B)))), s)
def UserLaw (f : V × V → M U V V) : Prop := ∀ s A B, f (.str A, .str B) s = (.ok (.bool (decide (UserMatches (lower A) (lower B)))), s)
/-- `h` is `a.b`, a host name, with no dot in `a`, and `b` has a dot or is `local`: the reach is `.b`. Else it is `h`. -/
def ReachLaw (f : V → M U V V) : Prop := ∀ s h, ∃ r, f (.str h) s = (.ok (.str r), s) ∧
  (∀ b, Reaches (fun t => decide (EndsNum 46 t)) h b → r = dot :: b) ∧ ((∀ b, ¬Reaches (fun t => decide (EndsNum 46 t)) h b) → r = h)
def StripLaw (f : V → M U V V) : Prop := ∀ s t, ∃ r, f (.str t) s = (.ok (.str r), s) ∧ Stripped t r
def UnmatchedLaw (f : V → M U V V) : Prop := ∀ s a m b g, f (.mat (a ++ m ++ b) a.length (a.length + m.length) g) s = (.ok (.str (a ++ b)), s)
def UpperCharLaw (f : V → M U V V) : Prop := ∀ s a b, isHex a = true → isHex b = true → f (.mat [37, a, b] 0 3 [.str [a, b]]) s = (.ok (.str [37, upH a, upH b]), s)
def EscapeLaw (f : V → M U V V) : Prop := ∀ s t, (Clean t → f (.str t) s = (.ok (.str (escaped (utf8 t))), s)) ∧
  ((∃ c ∈ t, UnicodeObj.isSurrogate c = true) → ∃ e, f (.str t) s = (.error (excOf e), s) ∧ e.className = "UnicodeEncodeError")
/-- The outcome `v` if urllib.parse accepts the host of the URL, else its ValueError -/
def Asked (nf : T → T) (ip : T → Option Bool) (r : Req) (s : U) (v : V) : R U := match refused nf ip r.url with | some e => (.error (excOf e), s) | none => (.ok v, s)
/-- The host of `n`: without a colon and digits at the end (a line feed after them stays), in lower case -/
def HostPart (n h : T) : Prop := (∃ a d e, n = a ++ 58 :: (d ++ e) ∧ d ≠ [] ∧ (∀ x ∈ d, digit x = true) ∧ (e = [] ∨ e = [10]) ∧ h = lower (a ++ e)) ∨ (¬EndsNum 58 n ∧ h = lower n)
def RequestHostLaw (nf : T → T) (ip : T → Option Bool) (f : Req → M U V V) : Prop := ∀ s r, ∃ h, HostPart (authority r) h ∧ f r s = Asked nf ip r s (.str h)
def EffHostLaw (nf : T → T) (ip : T → Option Bool) (f : Req → M U V V) : Prop := ∀ s r, ∃ h, HostPart (authority r) h ∧ f r s = Asked nf ip r s (.tup [.str h, .str (if dot ∈ h then h else h ++ cs ".local")])
def RequestPathLaw (nf : T → T) (ip : T → Option Bool) (f : Req → M U V V) : Prop := ∀ s r, Clean (pathOf r.url) → f r s = Asked nf ip r s (.str (slashed (escaped (utf8 (pathOf r.url)))))
def RequestPortLaw (f : Req → M U V V) : Prop := ∀ s (r : Req),
  (58 ∉ r.host → f r s = (.ok (.str (cs "80")), s)) ∧
  (∀ a p, r.host = a ++ 58 :: p → 58 ∉ a → f r s = (.ok (if (HttpMod.intOfStr p).isSome then .str p else .none), s))
def ThirdPartyLaw (nf : T → T) (ip : T → Option Bool) (f : Req → M U V V) : Prop := ∀ s r, ∃ h, HostPart (authority r) h ∧
  f r s = Asked nf ip r s (.bool (decide ¬Matches (fun t => decide (EndsNum 46 t)) (lower h) (lower (reachOf r.origin))))

theorem cutPort_is (n : T) : HostPart n (lower (cutPort n)) := by
  unfold cutPort HostPart
  cases h : tailNum 58 n with
  | none => right; refine ⟨fun h2 => ?_, rfl⟩
            have := (endsNum_iff (c := 58) (by decide) n).1 h2; rw [h] at this; cases this
  | some i =>
    left
    obtain ⟨a, d, e, h1, h2, h3, h4, h5⟩ := (tailNum_iff (by decide) n i).1 h
    refine ⟨a, d, e, h1, h3, h4, h5, ?_⟩
    dsimp only
    congr 1
    rw [h1, ← h2]; simp only [List.take_left']
    congr 1
    rcases h5 with rfl | rfl
    · rw [ite_eq_right]
      intro h6
      rw [List.append_nil, List.getLast?_append, List.getLast?_cons] at h6
      cases h7 : d.getLast? with
      | none => exact h3 (by simpa using h7)
      | some x => rw [h7] at h6; simp at h6; subst h6; exact absurd (h4 10 (List.mem_of_getLast? h7)) (by decide)
    · rw [ite_eq_left]; simp [List.getLast?_append, List.getLast?_cons]
theorem reachOf_is (h : T) : (∀ b, Reaches isIp h b → reachOf h = dot :: b) ∧ ((∀ b, ¬Reaches isIp h b) → reachOf h = h) := by
  have key : ∀ b, Reaches isIp h b → h.dropWhile (· ≠ dot) = dot :: b := by
    rintro b ⟨⟨a, ha, e⟩, _⟩
    rw [e]; exact dropWhile_all (by intro x hx; simp; rintro rfl; exact ha hx) (by simp)
  constructor
  · intro b hb
    have h1 := key b hb
    obtain ⟨⟨a, ha, e⟩, h2, h3⟩ := hb
    unfold reachOf; rw [h1, ite_eq_left]
    exact ⟨h2, by rw [e]; simp, by simpa using h3⟩
  · intro hn
    unfold reachOf; rw [ite_eq_right]
    rintro ⟨h1, h2, h3⟩
    obtain ⟨a, b, e, ha⟩ := List.eq_append_cons_of_mem h2
    have : h.dropWhile (· ≠ dot) = dot :: b := by
      rw [e]; exact dropWhile_all (by intro x hx; simp; rintro rfl; exact ha hx) (by simp)
    rw [this] at h3
    exact hn b ⟨⟨a, ha, e⟩, h1, h3⟩
end

/-! ### The laws -/

def HostValues : Prop := ∀ {U : Type}, HdnLaw (U := U) (fun t => isHDN W0 t) ∧ LiberalLaw (U := U) (fun t => liberalIsHDN W0 t) ∧
  DomainLaw (U := U) (fun a => domainMatch W1 a) ∧ UserLaw (U := U) (fun a => userDomainMatch W1 a) ∧ ReachLaw (U := U) (fun h => reach W1 h)
theorem hostValues_proven : HostValues := fun {U} =>
  ⟨isHDN_v, liberal_v, domainMatch_v, userDomainMatch_v, fun s h => ⟨_, reach_v s h, reachOf_is h⟩⟩
def RequestValues : Prop := ∀ {U : Type} (nf : T → T) (ip : T → Option Bool),
  StripLaw (U := U) (fun t => stripQuotes W0 t) ∧ UnmatchedLaw (U := U) (fun m => unmatched Wm m) ∧ UpperCharLaw (U := U) (fun m => uppercaseEscapedChar Wm m) ∧
  EscapeLaw (U := U) (fun t => escapePath Wp t) ∧ RequestHostLaw (U := U) nf ip (fun r => requestHost (W2 nf ip) r.v) ∧ EffHostLaw (U := U) nf ip (fun r => effRequestHost (W3 nf ip) r.v) ∧
  RequestPathLaw (U := U) nf ip (fun r => requestPath (W2 nf ip) r.v) ∧ RequestPortLaw (U := U) (fun r => requestPort (W2 nf ip) r.v) ∧ ThirdPartyLaw (U := U) nf ip (fun r => isThirdParty (W3 nf ip) r.v)
theorem requestValues_proven : RequestValues := fun {U} nf ip => by
  refine ⟨fun s t => ⟨_, stripQuotes_v s t, unq_is t⟩, unmatched_v, fun s a b ha hb => ?_, fun s t => ⟨escapePath_v s, escapePath_bad s⟩, fun s r => ⟨_, cutPort_is _, ?_⟩, fun s r => ⟨_, cutPort_is _, ?_⟩,
    fun s r h => requestPath_v nf ip s r h, fun s r => ⟨fun h => ?_, fun a p h1 h2 => ?_⟩, fun s r => ⟨_, cutPort_is _, ?_⟩⟩
  · dsimp only; rw [upperChar_v, upper_hex ha hb]
  · exact requestHost_v nf ip s r
  · exact effRequestHost_v nf ip s r
  · dsimp only; rw [requestPort_v, ite_eq_right h]; rfl
  · dsimp only
    have h3 : r.host.dropWhile (· ≠ 58) = 58 :: p := by
      rw [h1]; exact dropWhile_all (by intro x hx; simp; rintro rfl; exact h2 hx) (by simp)
    rw [requestPort_v, ite_eq_left (by rw [h1]; simp), h3]; rfl
  · exact isThirdParty_v nf ip s r

/-! ### Wrong functions -/

/-- Takes addresses for names; does not look at the last character; does not know the empty text -/
theorem hdn_w1 : ¬HdnLaw (U := Unit) (on1 fun t => .bool (decide (t ≠ [] ∧ t.head? ≠ some dot ∧ t.getLast? ≠ some dot))) := fun h => absurd (congrArg gotB (h () (cs "1.2.3.4"))) (by decide)
theorem hdn_w2 : ¬HdnLaw (U := Unit) (on1 fun t => .bool (decide (¬EndsNum 46 t ∧ t ≠ [] ∧ t.head? ≠ some dot))) := fun h => absurd (congrArg gotB (h () (cs "a.b."))) (by decide)
theorem hdn_w3 : ¬HdnLaw (U := Unit) (on1 fun t => .bool (decide (¬EndsNum 46 t ∧ t.head? ≠ some dot ∧ t.getLast? ≠ some dot))) := fun h => absurd (congrArg gotB (h () [])) (by decide)
/-- `$` as the very end only; every text with digits at the end; the digits only at the start -/
theorem liberal_w1 : ¬LiberalLaw (U := Unit) (on1 fun t => .bool (decide (¬(EndsNum 46 t ∧ t.getLast? ≠ some 10)))) := fun h => absurd (congrArg gotB (h () (cs "1.2\n"))) (by decide)
theorem liberal_w2 : ¬LiberalLaw (U := Unit) (on1 fun t => .bool (!(t.getLast?.any digit))) := fun h => absurd (congrArg gotB (h () (cs "a1"))) (by decide)
theorem liberal_w3 : ¬LiberalLaw (U := Unit) (on1 fun t => .bool (!(t.head?.any digit))) := fun h => absurd (congrArg gotB (h () (cs "1a.com"))) (by decide)
/-- Only equal names; case matters; a `B` without its dot -/
theorem domain_w1 : ¬DomainLaw (U := Unit) (on2 fun a b => .bool (lower a == lower b)) := fun h => absurd (congrArg gotB (h () (cs "x.y.com") (cs ".y.com"))) (by decide)
theorem domain_w2 : ¬DomainLaw (U := Unit) (on2 fun a b => .bool (decide (Matches isIp a b))) := fun h => absurd (congrArg gotB (h () (cs "x.y.com") (cs ".Y.com"))) (by decide)
theorem domain_w3 : ¬DomainLaw (U := Unit) (on2 fun a b => .bool ((lower b).isSuffixOf (lower a))) := fun h => absurd (congrArg gotB (h () (cs "x.y.com") (cs "y.com"))) (by decide)
/-- The rule of `domain_match`; a suffix without a dot; addresses by their ends -/
theorem user_w1 : ¬UserLaw (U := Unit) (on2 fun a b => .bool (decide (Matches isIp (lower a) (lower b)))) := fun h => absurd (congrArg gotB (h () (cs "a.b.") (cs ".b."))) (by decide)
theorem user_w2 : ¬UserLaw (U := Unit) (on2 fun a b => .bool ((lower b).isSuffixOf (lower a))) := fun h => absurd (congrArg gotB (h () (cs "xa.com") (cs "a.com"))) (by decide)
theorem user_w3 : ¬UserLaw (U := Unit) (on2 fun a b => .bool (lower a == lower b || (b.head? == some dot && (lower b).isSuffixOf (lower a)))) := fun h => absurd (congrArg gotB (h () (cs "1.2.3.4") (cs ".3.4"))) (by decide)
theorem reach_no {b : T} {r : T} (f : V → M Unit V V) (t : T) (hr : Reaches (fun t => decide (EndsNum 46 t)) t b) (hg : gotT (f (.str t) ()) = some r) (hne : r ≠ dot :: b) : ¬ReachLaw f := by
  intro h; obtain ⟨x, h1, h2, _⟩ := h () t
  rw [h1] at hg; have : some x = some r := hg
  cases this; exact hne (h2 b hr)
/-- The host itself; without the dot; `local` not known; the part after the last dot -/
theorem reach_w1 : ¬ReachLaw (U := Unit) (on1 .str) := reach_no (b := cs "acme.com") _ (cs "www.acme.com") ⟨⟨cs "www", by decide, by decide⟩, by decide, by decide⟩ rfl (by decide)
theorem reach_w2 : ¬ReachLaw (U := Unit) (on1 fun h => .str (reachOf h).tail) := reach_no (b := cs "acme.com") _ (cs "www.acme.com") ⟨⟨cs "www", by decide, by decide⟩, by decide, by decide⟩ rfl (by decide)
theorem reach_w3 : ¬ReachLaw (U := Unit) (on1 fun h => .str (if dot ∈ (h.dropWhile (· ≠ dot)).tail then h.dropWhile (· ≠ dot) else h)) := reach_no (b := cs "local") _ (cs "acme.local") ⟨⟨cs "acme", by decide, by decide⟩, by decide, by decide⟩ rfl (by decide)
theorem strip_no {r : T} (f : V → M Unit V V) (t : T) (hg : gotT (f (.str t) ()) = some r) (hne : unq t ≠ r) : ¬StripLaw f := by
  intro h; obtain ⟨x, h1, h2⟩ := h () t
  rw [h1] at hg; have : some x = some r := hg
  cases this; apply hne
  obtain ⟨a, b, e, ha, hb⟩ := h2
  rcases ha with rfl | ⟨rfl, ha⟩ <;> rcases hb with rfl | ⟨rfl, hb⟩ <;> subst e <;> simp_all [unq]
/-- All quotation marks; only the one in front; only a pair of them -/
theorem strip_w1 : ¬StripLaw (U := Unit) (on1 fun t => .str (t.filter (· ≠ 34))) := strip_no _ (cs "\"\"a\"") rfl (by decide)
theorem strip_w2 : ¬StripLaw (U := Unit) (on1 fun t => .str (if t.head? = some 34 then t.tail else t)) := strip_no _ (cs "\"a\"") rfl (by decide)
theorem strip_w3 : ¬StripLaw (U := Unit) (on1 fun t => .str (if t.head? = some 34 ∧ t.getLast? = some 34 then t.tail.dropLast else t)) := strip_no _ (cs "a\"") rfl (by decide)
/-- The text before the match; after it; the match -/
theorem unmatched_w1 : ¬UnmatchedLaw (U := Unit) (fun v => match v with | .mat t i _ _ => pure (.str (t.take i)) | _ => unmodelled) := fun h => absurd (congrArg gotT (h () (cs "a") (cs "b") (cs "c") [])) (by decide)
theorem unmatched_w2 : ¬UnmatchedLaw (U := Unit) (fun v => match v with | .mat t _ j _ => pure (.str (t.drop j)) | _ => unmodelled) := fun h => absurd (congrArg gotT (h () (cs "a") (cs "b") (cs "c") [])) (by decide)
theorem unmatched_w3 : ¬UnmatchedLaw (U := Unit) (fun v => match v with | .mat t i j _ => pure (.str ((t.take j).drop i)) | _ => unmodelled) := fun h => absurd (congrArg gotT (h () (cs "a") (cs "b") (cs "c") [])) (by decide)
/-- The match as it is; without `%`; in lower case -/
theorem upperChar_w1 : ¬UpperCharLaw (U := Unit) (fun v => match v with | .mat t _ _ _ => pure (.str t) | _ => unmodelled) := fun h => absurd (congrArg gotT (h () 97 98 (by decide) (by decide))) (by decide)
theorem upperChar_w2 : ¬UpperCharLaw (U := Unit) (fun v => match v with | .mat t _ _ _ => pure (.str (upper t).tail) | _ => unmodelled) := fun h => absurd (congrArg gotT (h () 97 98 (by decide) (by decide))) (by decide)
theorem upperChar_w3 : ¬UpperCharLaw (U := Unit) (fun v => match v with | .mat t _ _ _ => pure (.str (lower t)) | _ => unmodelled) := fun h => absurd (congrArg gotT (h () 65 66 (by decide) (by decide))) (by decide)
theorem clean_of {t : T} (h : ∀ c ∈ t, c < 128) : Clean t := fun c hc => ⟨by have := h c hc; simp [UnicodeObj.maxUnicode]; omega, by have := h c hc; simp [UnicodeObj.isSurrogate]; omega⟩
/-- Escapes a `%` that begins an escape; leaves the escapes in lower case; leaves a blank -/
theorem escape_w1 : ¬EscapeLaw (U := Unit) (on1 fun t => .str ((utf8 t).flatMap (TextLibs.Url.quoteSpec (cs "/;:@&=+$,!~*'()")))) := fun h => absurd (congrArg gotT ((h () (cs "%41")).1 (clean_of (by decide)))) (by decide)
theorem escape_w2 : ¬EscapeLaw (U := Unit) (on1 fun t => .str ((utf8 t).flatMap (TextLibs.Url.quoteSpec pathSafe))) := fun h => absurd (congrArg gotT ((h () (cs "%c3")).1 (clean_of (by decide)))) (by decide)
theorem escape_w3 : ¬EscapeLaw (U := Unit) (on1 fun t => .str (upEsc t)) := fun h => absurd (congrArg gotT ((h () (cs "a b")).1 (clean_of (by decide)))) (by decide)
end PyLean.CoreLibs.ValMod
