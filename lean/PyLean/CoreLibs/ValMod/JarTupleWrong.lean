import PyLean.CoreLibs.ValMod.JarCookie

/-! # Wrong bodies for `JarTuple.lean` and `JarCookie.lean`, each refuted on actual values; the closed statements -/

namespace PyLean.CoreLibs.ValMod.Jt.Wrong

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.CoreLibs.ValMod.Uq (dget dset)
open PyLean.CoreLibs.ValMod.Jt

/-- ASCII letters in lower case; numbers of one digit -/
def w0 : Wt := ⟨fun t => t.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c, fun t => match t with | [c] => if 48 ≤ c ∧ c ≤ 57 then some ((c : Int) - 48) else none | _ => none, 1000⟩

/-! `_normalized_cookie_tuples` -/
abbrev NoF := Wt → List ((T × Val) × List (T × Val)) → Except V (List Tup)
/-- An expires after a max-age replaces it. -/
def noLast : NoF := fun w l => normTuples w (l.map fun c => (c.1, if (firstOf w c.2 (cs "expires")).isSome then c.2.filter (fun p => norm w p.1 ≠ cs "max-age") else c.2))
/-- Unknown names in lower case too -/
def noLower : NoF := fun w l => normTuples w (l.map fun c => (c.1, c.2.map fun p => (w.lower p.1, p.2)))
/-- The last value of an attribute counts. -/
def noRev : NoF := fun w l => normTuples w (l.map fun c => (c.1, c.2.reverse))
/-- A path without a value is left out, and the cookie is kept. -/
def noKeep : NoF := fun w l => normTuples w (l.map fun c => (c.1, c.2.filter fun p => ¬(norm w p.1 = cs "path" ∧ p.2 = .missing)))
/-- max-age is not added to the time. -/
def noNow : NoF := fun w l => normTuples { w with now := 0 } l

theorem split_nil {A : Type} {x : A} {pre post : List A} {p : A} (h : [x] = pre ++ p :: post) : pre = [] ∧ p = x ∧ post = [] := by
  cases pre with
  | nil => injection h with h1 h2; exact ⟨rfl, h1.symm, h2.symm⟩
  | cons a l => simp at h
/-- What the specification says of one set of pairs, none of which is a fault or a max-age without a value -/
theorem one_reads {F : NoF} (hF : NormSpec F) (c : (T × Val) × List (T × Val)) (h1 : ∀ p ∈ c.2, p.2 ≠ .missing) (h2 : ∀ p ∈ c.2, norm w0 p.1 = cs "domain" → ∃ t, p.2 = .text t) (h3 : ∀ p ∈ c.2, ¬(norm w0 p.1 = cs "max-age" ∧ ∃ t, p.2 = .text t ∧ w0.toInt t = none)) :
    ∃ std rest, F w0 [c] = .ok [(c.1.1, c.1.2, std, rest)] ∧ Reads w0 c.2 std rest := by
  obtain ⟨rs, h4, h5⟩ := (hF w0 [c] (by intro d hd p hp e; rw [List.mem_singleton] at hd; subst hd; exact .inr (h2 p hp e))).2 (by
    rintro ⟨d, hd, pre, p, post, e, h, _⟩; rw [List.mem_singleton] at hd; subst hd; exact h1 p (by rw [e]; simp) h.2)
  cases h4 with
  | cons h6 h7 =>
    cases h7
    rcases h6 with ⟨⟨pre, p, post, e, h⟩, _⟩ | ⟨_, std, rest, rfl, h⟩
    · exfalso; rcases h with ⟨_, h, _⟩ | h
      · exact h1 p (by rw [e]; simp) h
      · exact h3 p (by rw [e]; simp) h
    · exact ⟨std, rest, h5, h⟩
instance pairsEq : DecidableEq (List (T × Val)) := inferInstance
instance tupEq : DecidableEq Tup := @instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ pairsEq pairsEq))
instance okEq : DecidableEq (Option (List Tup)) := by
  haveI : DecidableEq (List Tup) := by haveI := tupEq; infer_instance
  infer_instance
def okN (r : Except V (List Tup)) : Option (List Tup) := r.toOption
theorem no_no (F : NoF) (ps : List (T × Val)) (std rest : List (T × Val)) (h1 : ∀ p ∈ ps, p.2 ≠ .missing) (h2 : ∀ p ∈ ps, norm w0 p.1 ≠ cs "domain") (h3 : ∀ p ∈ ps, norm w0 p.1 = cs "max-age" → p.2 = .text [53])
    (e : okN (F w0 [((cs "a", .yes), ps)]) = some [(cs "a", .yes, std, rest)]) (h : Reads w0 ps std rest → False) : ¬NormSpec F := fun hF => by
  obtain ⟨s, r, h4, h5⟩ := one_reads hF ((cs "a", .yes), ps) h1 (fun p hp e => absurd e (h2 p hp)) (by
    rintro p hp ⟨e, t, h6, h7⟩; rw [h3 p hp e] at h6; injection h6 with h6; subst h6; exact absurd h7 (by decide))
  rw [h4] at e
  have e := Option.some.inj (show some _ = some _ from e)
  injection e with e; injection e with _ e; injection e with _ e; injection e with e1 e2; subst e1 e2
  exact h h5
theorem not_noLast : ¬NormSpec noLast := no_no _ [(cs "Max-Age", .text [53]), (cs "expires", .num 7)] [(cs "expires", .num 7)] [] (by decide) (by decide) (by decide) (by decide +kernel) fun h => absurd h.expires (by decide +kernel)
theorem not_noNow : ¬NormSpec noNow := no_no _ [(cs "max-age", .text [53])] [(cs "expires", .num 5)] [] (by decide) (by decide) (by decide) (by decide +kernel) fun h => absurd h.expires (by decide +kernel)
theorem not_noLower : ¬NormSpec noLower := no_no _ [(cs "Foo", .text [53])] [] [(cs "foo", .text [53])] (by decide) (by decide) (by decide) (by decide +kernel) fun h => absurd (h.rest (cs "Foo")) (by decide +kernel)
theorem not_noRev : ¬NormSpec noRev := no_no _ [(cs "path", .text [53]), (cs "PATH", .text [54])] [(cs "path", .text [54])] [] (by decide) (by decide) (by decide) (by decide +kernel) fun h => absurd (h.value (cs "path") (by decide)) (by decide +kernel)
theorem not_noKeep : ¬NormSpec noKeep := fun hF => by
  obtain ⟨rs, h1, h2⟩ := (hF w0 [((cs "a", .yes), [(cs "path", .missing)])] (by
    intro c hc p hp _; rw [List.mem_singleton] at hc; subst hc; rw [List.mem_singleton] at hp; subst hp; exact .inl rfl)).2 (by
    rintro ⟨c, hc, pre, p, post, e, h, _⟩; rw [List.mem_singleton] at hc; subst hc
    obtain ⟨_, rfl, _⟩ := split_nil e; exact absurd h.1 (by decide))
  cases h1 with
  | cons h3 h4 =>
    cases h4
    rcases h3 with ⟨_, rfl⟩ | ⟨h, _⟩
    · exact absurd (congrArg (fun r => (okN r).map List.length) h2) (by decide +kernel)
    · exact h ⟨[], _, [], rfl, .inl ⟨by decide, rfl, by simp⟩⟩

/-! `_cookie_from_cookie_tuple` -/
abbrev CoF := Wt → Rq → Tup → Option Ck × Option (T × T × T)
def q0 : Rq := ⟨cs "/a/b", cs "h.local", .text (cs "80"), id, fun c => c == 32⟩
/-- Version 1 also leaves the last slash of the default path out. -/
def coSlash : CoF := fun w q t => let r := cookieFrom w q t; (r.1.map fun c => if c.pathSpecified = false ∧ 1 < c.path.length ∧ c.path.getLast? = some 47 then { c with path := c.path.dropLast } else c, r.2)
/-- A cookie that expires now is kept. -/
def coNow : CoF := fun w q t => cookieFrom { w with now := w.now - 1 } q t
/-- No dot is put before the domain. -/
def coDot : CoF := fun w q t => let r := cookieFrom w q t; (r.1.map fun c => if c.domainSpecified = true ∧ c.domainInitialDot = false then { c with domain := c.domain.drop 1 } else c, r.2)
/-- A port without a value is that of any request. -/
def coPort : CoF := fun w q t => cookieFrom w { q with port := .missing } t
/-- An old cookie is not cleared. -/
def coClear : CoF := fun w q t => ((cookieFrom w q t).1, none)
/-- For a tuple whose version is 1, with a cookie as the answer -/
theorem co_no (F : CoF) (std : List (T × Val)) (hv : dget std (cs "version") = some (.num 1)) (ht : Typed std) (h : ∀ v path pg dom dg dot port sg, v = some 1 → Path q0 std v path pg → Domain q0 std dom dg dot → Port q0 std port sg →
    (∃ n, dget std (cs "expires") = some (.num n) ∧ n ≤ w0.now ∧ F w0 q0 (cs "a", .yes, std, []) = (none, some (dom, path, cs "a"))) ∨
    (∃ c, F w0 q0 (cs "a", .yes, std, []) = (some c, none) ∧ c.path = path ∧ c.domain = dom ∧ c.port = port ∧ ∀ n, dget std (cs "expires") = some (.num n) → w0.now < n) → False) : ¬CookieSpec F := fun hF => by
  have ver : ∀ v, Version w0 std v → v = some 1 := by
    rintro v (⟨h, _⟩ | ⟨n, rfl, _, h | ⟨t, h, _⟩⟩) <;> rw [hv] at h
    · cases h
    · injection h with h; injection h with h; rw [h]
    · injection h with h; cases h
  rcases hF w0 q0 (cs "a", .yes, std, []) ht with ⟨h1, _⟩ | ⟨v, path, pg, dom, dg, dot, port, sg, h1, h2, h3, h4, h5⟩
  · exact h1 ⟨some 1, .inr ⟨1, rfl, by decide, .inl hv⟩⟩
  · refine h v path pg dom dg dot port sg (ver v h1) h2 h3 h4 ?_
    rcases h5 with h5 | ⟨c, a1, _, _, _, _, a6, _, a8, _, _, a11, _, _, _, _, a16⟩
    · exact .inl h5
    · refine .inr ⟨c, a1, a6, a8, a11, fun n hn => ?_⟩
      dsimp only at a16; rcases a16 with ⟨h, _⟩ | ⟨m, h, h2, _⟩
      · rw [hn] at h; cases h
      · rw [hn] at h; injection h with h; injection h with h; omega
theorem typed_of_all (std : List (T × Val)) (h : ∀ p ∈ std, (p.1 = cs "version" ∧ p.2 = .num 1) ∨ (p.1 = cs "domain" ∧ p.2 = .text (cs "x")) ∨ (p.1 = cs "expires" ∧ p.2 = .num 1000) ∨ (p.1 = cs "port" ∧ p.2 = .missing)) : Typed std := by
  have key : ∀ k v, dget std k = some v → (k, v) ∈ std := by
    intro k v; clear h; induction std with
    | nil => intro h; cases h
    | cons p r ih => intro h; unfold dget at h; split at h
                     · rename_i e; injection h with h; subst e h; simp
                     · simp [ih h]
  refine ⟨fun k hk v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩ <;> rcases h _ (key _ _ hv) with ⟨e, e2⟩ | ⟨e, e2⟩ | ⟨e, e2⟩ | ⟨e, e2⟩ <;> dsimp only at e e2 <;> subst e2
  all_goals first
    | exact .inl rfl
    | exact ⟨_, rfl⟩
    | exact .inr ⟨_, rfl⟩
    | (subst e; exact absurd hk (by decide))
    | exact absurd e (by decide)
theorem not_coSlash : ¬CookieSpec coSlash := co_no _ [(cs "version", .num 1)] rfl (typed_of_all _ (by decide)) (by
  rintro v path pg dom dg dot port sg rfl hp _ _ (⟨n, h, _⟩ | ⟨c, h, rfl, _⟩)
  · cases h
  · have hc := congrArg (fun r => r.1.map fun c => c.path) h
    rcases hp with ⟨_, t, _, h, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨a, b, h, h2, h3⟩⟩
    · cases h
    · exact absurd h (by decide)
    · have : c.path = cs "/a" := Option.some.inj (hc.symm.trans (by decide +kernel))
      rw [this, if_neg (by simp), if_neg (by simp)] at h3
      have := congrArg List.getLast? h3
      rw [List.getLast?_append, show (cs "/a").getLast? = some 97 by decide] at this; simp at this)
theorem not_coDot : ¬CookieSpec coDot := co_no _ [(cs "version", .num 1), (cs "domain", .text (cs "x"))] rfl (typed_of_all _ (by decide)) (by
  rintro v path pg dom dg dot port sg rfl _ hd _ (⟨n, h, _⟩ | ⟨c, h, _, rfl, _⟩)
  · cases h
  · have : c.domain = cs "x" := Option.some.inj ((congrArg (fun r => r.1.map fun c => c.domain) h).symm.trans (by decide +kernel))
    rcases hd with ⟨_, _, h, _⟩ | ⟨_, t, h, _⟩
    · cases h
    · rw [this] at h; injection h with h; exact absurd h (by decide))
theorem not_coPort : ¬CookieSpec coPort := co_no _ [(cs "version", .num 1), (cs "port", .missing)] rfl (typed_of_all _ (by decide)) (by
  rintro v path pg dom dg dot port sg rfl _ _ hp (⟨n, h, _⟩ | ⟨c, h, _, _, rfl, _⟩)
  · cases h
  · have : c.port = .missing := Option.some.inj ((congrArg (fun r => r.1.map fun c => c.port) h).symm.trans (by decide +kernel))
    rcases hp with ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, t, u, h, _⟩
    · cases h
    · rw [this] at h; cases h
    · cases h)
theorem not_coNow : ¬CookieSpec coNow := co_no _ [(cs "version", .num 1), (cs "expires", .num 1000)] rfl (typed_of_all _ (by decide)) (by
  rintro v path pg dom dg dot port sg rfl _ _ _ (⟨n, _, _, h⟩ | ⟨c, _, _, _, _, h⟩)
  · exact absurd (congrArg (fun r => r.1.isSome) h : _ = false) (by decide +kernel)
  · exact absurd (h 1000 rfl) (by decide))
theorem not_coClear : ¬CookieSpec coClear := co_no _ [(cs "version", .num 1), (cs "expires", .num 1000)] rfl (typed_of_all _ (by decide)) (by
  rintro v path pg dom dg dot port sg rfl _ _ _ (⟨n, _, _, h⟩ | ⟨c, _, _, _, _, h⟩)
  · exact absurd (congrArg (fun r => r.2.isSome) h : _ = true) (by decide +kernel)
  · exact absurd (h 1000 rfl) (by decide))

/-! `_cookies_from_attrs_set` -/
abbrev CsF := Wt → Rq → List ((T × Val) × List (T × Val)) → Except V (List Ck × List (T × T × T))
/-- The last cookie comes first. -/
def csRev : CsF := fun w q l => cookiesFrom w q l.reverse
/-- Only the cookies up to one that is dropped -/
def csStop : CsF := fun w q l => cookiesFrom w q (l.takeWhile fun c => match cookiesFrom w q [c] with | .ok ([], _) => false | _ => true)
/-- A set that raises is left out: what was perhaps meant. -/
def csSkip : CsF := fun w q l => cookiesFrom w q (l.filter fun c => match normTuples w [c] with | .error _ => false | _ => true)
def ck (n : T) (ps : List (T × Val)) : (T × Val) × List (T × Val) := ((n, .yes), ps)
/-- The names of the cookies, for sets of which none raises; the first is dropped, or both are made -/
theorem names_of {F : CsF} (hF : CookiesSpec F) (l : List ((T × Val) × List (T × Val))) (hl : ∀ c ∈ l, c.2 = [] ∨ c.2 = [(cs "path", .missing)]) :
    ∃ r, F w0 q0 l = .ok r ∧ r.1.map (·.name) = (l.filter fun c => decide (c.2 = [])).map fun c => c.1.1 := by
  obtain ⟨rs, h1, h2⟩ := (hF w0 q0 l (by
    intro c hc p hp; rcases hl c hc with h | h
    · rw [h] at hp; cases hp
    · rw [h, List.mem_singleton] at hp; subst hp; exact ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩)).2 (by
    rintro ⟨c, hc, pre, p, post, e, h, _⟩; rcases hl c hc with h2 | h2
    · rw [h2] at e; simp at e
    · rw [h2] at e; obtain ⟨_, rfl, _⟩ := split_nil e; exact absurd h.1 (by decide))
  refine ⟨_, h2, ?_⟩
  clear h2
  dsimp only
  induction h1 with
  | nil => rfl
  | @cons c r l rs hc _ ih =>
    have ih := ih fun c hc => hl c (by simp [hc])
    obtain ⟨t, h3, h4⟩ := hc
    rcases hl c (by simp) with h | h
    · rcases h3 with ⟨⟨pre, p, post, e, _⟩, _⟩ | ⟨_, std, rest, rfl, R⟩
      · rw [h] at e; simp at e
      · rw [h] at R
        rcases h4 with ⟨h4, _⟩ | ⟨v, path, pg, dom, dg, dot, port, sg, _, _, _, _, ⟨n, h5, _⟩ | ⟨ck, rfl, _, h5, _⟩⟩
        · exact absurd ⟨none, .inl ⟨R.value _ (by simp), rfl⟩⟩ h4
        · dsimp only at h5; rw [R.expires] at h5; cases h5
        · rw [List.filterMap_cons, List.filter_cons, if_pos (by simp [h])]; simp only [List.map_cons]; rw [ih, h5]
    · rcases h3 with ⟨_, rfl⟩ | ⟨h3, _⟩
      · dsimp only at h4; subst h4; rw [List.filterMap_cons, List.filter_cons, if_neg (by simp [h])]; exact ih
      · exact absurd ⟨[], _, [], h, .inl ⟨by decide, rfl, by simp⟩⟩ h3
def nm (r : Except V (List Ck × List (T × T × T))) : Option (List T) := r.toOption.map fun r => r.1.map (·.name)
theorem not_csRev : ¬CookiesSpec csRev := fun hF => by
  obtain ⟨r, h1, h2⟩ := names_of hF [ck (cs "a") [], ck (cs "b") []] (by decide)
  have := congrArg nm h1
  rw [show nm (.ok r) = some (r.1.map (·.name)) from rfl, h2] at this; exact absurd this (by decide +kernel)
theorem not_csStop : ¬CookiesSpec csStop := fun hF => by
  obtain ⟨r, h1, h2⟩ := names_of hF [ck (cs "a") [(cs "path", .missing)], ck (cs "b") []] (by decide)
  have := congrArg nm h1
  rw [show nm (.ok r) = some (r.1.map (·.name)) from rfl, h2] at this; exact absurd this (by decide +kernel)
theorem not_csSkip : ¬CookiesSpec csSkip := fun hF => by
  have := (hF w0 q0 [ck (cs "a") [(cs "max-age", .missing)]] (by
    intro c hc p hp; rw [List.mem_singleton] at hc; subst hc; rw [show (ck (cs "a") [(cs "max-age", .missing)]).2 = [(cs "max-age", .missing)] from rfl, List.mem_singleton] at hp; subst hp
    exact ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩)).1 ⟨ck (cs "a") [(cs "max-age", .missing)], by simp, [], (cs "max-age", .missing), [], rfl, ⟨by decide, rfl⟩, by simp⟩
  exact absurd (congrArg (fun r => r.toOption.isSome) this) (by decide +kernel)

end PyLean.CoreLibs.ValMod.Jt.Wrong

namespace PyLean.CoreLibs.ValMod.Jt

def CookieTupleValues : Prop := NormSpec normTuples ∧ CookieSpec cookieFrom ∧ CookiesSpec cookiesFrom
theorem cookieTupleValues : CookieTupleValues := ⟨norm_spec, cookie_spec, cookies_spec⟩

/-- A cookie that is made when its header stands alone is also made when there is another header. -/
def OthersKept (F : Wt → List ((T × Val) × List (T × Val)) → Except V (List Tup)) : Prop :=
  ∀ w a b t, F w [a] = .ok [t] → ∃ l, F w [a, b] = .ok l ∧ t ∈ l
def OthersKeptBody : Prop := OthersKept normTuples
open PyLean.CoreLibs.Cli (cs) in
theorem othersKept_refuted : ¬OthersKeptBody := fun h => by
  obtain ⟨l, h1, _⟩ := h Wrong.w0 ((cs "a", .yes), []) ((cs "b", .yes), [(cs "max-age", .missing)]) (cs "a", .yes, [], []) rfl
  exact absurd (congrArg (fun r => r.toOption.isSome) h1 : _ = true) (by decide +kernel)

end PyLean.CoreLibs.ValMod.Jt
