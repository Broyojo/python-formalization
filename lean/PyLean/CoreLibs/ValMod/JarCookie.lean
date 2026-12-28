import PyLean.CoreLibs.ValMod.JarTuple

/-! # `_cookie_from_cookie_tuple` and `_cookies_from_attrs_set` on actual values (`Lib/http/cookiejar.py:1500-1601`) -/

namespace PyLean.CoreLibs.ValMod.Jt

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.CoreLibs.ValMod.Uq (dget dset)

/-- What the request says: request_path, the second part of eff_request_host, request_port; and escape_path,
and the characters that `\s` matches -/
structure Rq where
  path : T
  erhn : T
  port : Val
  escape : T → T
  space : Nat → Bool

/-- The arguments of `Cookie` -/
structure Ck where
  version : Option Int
  name : T
  value : Val
  port : Val
  portSpecified : Bool
  domain : T
  domainSpecified : Bool
  domainInitialDot : Bool
  path : T
  pathSpecified : Bool
  secure : Val
  expires : Option Int
  discard : Val
  comment : Val
  commentUrl : Val
  rest : List (T × Val)
deriving DecidableEq

/-- `t.rfind(c)`, `none` for -1 -/
def rfind (c : Nat) : T → Option Nat
  | [] => none
  | x :: r => match rfind c r with | some i => some (i + 1) | none => if x = c then some 0 else none
def textV : Val → T | .text t => t | _ => []
def startsDot (t : T) : Bool := t.head? == some 46

/-- `_cookie_from_cookie_tuple(tup, request)` (`:1500-1592`), with the arguments of the call of `self.clear`, if there is one.
False is `.num 0`, None `.missing`, True `.yes`. -/
def cookieFrom (w : Wt) (q : Rq) (tup : Tup) : Option Ck × Option (T × T × T) :=
  let (name, value, standard, rest) := tup
  let domain := dget standard (cs "domain")
  let path := dget standard (cs "path")
  let port := dget standard (cs "port")
  let expires := dget standard (cs "expires")
  let version : Option (Option Int) := match dget standard (cs "version") with
    | some (.text t) => match w.toInt t with
      | none => none
      | some n => if n < 0 then none else some (some n)
    | some (.num n) => if n < 0 then none else some (some n)
    | some .yes => some (some 1)
    | _ => some none
  match version with
  | none => (none, none)
  | some version =>
    let secure := (dget standard (cs "secure")).getD (.num 0)
    let discard := (dget standard (cs "discard")).getD (.num 0)
    let comment := (dget standard (cs "comment")).getD .missing
    let commentUrl := (dget standard (cs "commenturl")).getD .missing
    let (path, pathSpecified) : T × Bool :=
      if path.isSome ∧ path ≠ some (.text []) then (q.escape (textV (path.getD .missing)), true)
      else
        let p := match rfind 47 q.path with
          | some i => if version = some 0 then q.path.take i else q.path.take (i + 1)
          | none => q.path
        (if p.length = 0 then [47] else p, false)
    let domainSpecified := domain.isSome
    let dot := domainSpecified && startsDot (textV (domain.getD .missing))
    let dom := match domain with
      | none => q.erhn
      | some d => if startsDot (textV d) then textV d else 46 :: textV d
    let (port, portSpecified) : Val × Bool := match port with
      | some .missing => (q.port, false)
      | some p => (.text ((textV p).filter fun c => !q.space c), true)
      | none => (.missing, false)
    let make := fun e d => some (⟨version, name, value, port, portSpecified, dom, domainSpecified, dot, path, pathSpecified, secure, e, d, comment, commentUrl, rest⟩ : Ck)
    match expires with
    | none => (make none .yes, none)
    | some (.num n) => if n ≤ w.now then (none, some (dom, path, name)) else (make (some n) discard, none)
    | some _ => (none, none)

/-- `_cookies_from_attrs_set(attrs_set, request)` (`:1594-1601`), with the calls of `self.clear` in their order -/
def cookiesFrom (w : Wt) (q : Rq) (l : List ((T × Val) × List (T × Val))) : Except V (List Ck × List (T × T × T)) :=
  (normTuples w l).map fun tuples => tuples.foldl (fun acc tup =>
    let r := cookieFrom w q tup
    (match r.1 with | some c => acc.1 ++ [c] | none => acc.1, match r.2 with | some c => acc.2 ++ [c] | none => acc.2)) ([], [])

/-! ## The specification -/

/-- The version of a cookie, if it is a number that is not negative, or if there is none -/
def Version (w : Wt) (std : List (T × Val)) (v : Option Int) : Prop :=
  (dget std (cs "version") = none ∧ v = none) ∨ ∃ n, v = some n ∧ 0 ≤ n ∧ (dget std (cs "version") = some (.num n) ∨ ∃ t, dget std (cs "version") = some (.text t) ∧ w.toInt t = some n)
/-- The path, and if it was given: the given one, escaped; else that of the request up to its last slash, without
this one for version 0; never empty -/
def Path (q : Rq) (std : List (T × Val)) (v : Option Int) (path : T) (own : Bool) : Prop :=
  (own = true ∧ ∃ t, t ≠ [] ∧ dget std (cs "path") = some (.text t) ∧ path = q.escape t) ∨
  (own = false ∧ (dget std (cs "path") = none ∨ dget std (cs "path") = some (.text [])) ∧
    ((47 ∉ q.path ∧ path = if q.path = [] then [47] else q.path) ∨
     ∃ a b, q.path = a ++ 47 :: b ∧ 47 ∉ b ∧ path = if v = some 0 ∧ a ≠ [] then a else if v = some 0 then [47] else a ++ [47]))
/-- The domain, if it was given, and if with a dot at its start: this one with a dot before it, else the host -/
def Domain (q : Rq) (std : List (T × Val)) (dom : T) (own dot : Bool) : Prop :=
  (own = false ∧ dot = false ∧ dget std (cs "domain") = none ∧ dom = q.erhn) ∨
  (own = true ∧ ∃ t, dom = 46 :: t ∧ ((dot = true ∧ dget std (cs "domain") = some (.text dom)) ∨ (dot = false ∧ dget std (cs "domain") = some (.text t) ∧ ∀ r, t ≠ 46 :: r)))
/-- The port, and if it was given: a text of ports is taken without its white space; an attribute without a value
is the port of the request -/
def Port (q : Rq) (std : List (T × Val)) (port : Val) (own : Bool) : Prop :=
  (own = false ∧ ((dget std (cs "port") = none ∧ port = .missing) ∨ (dget std (cs "port") = some .missing ∧ port = q.port))) ∨
  (own = true ∧ ∃ t u, dget std (cs "port") = some (.text t) ∧ port = .text u ∧ u.Sublist t ∧ (∀ c ∈ u, q.space c = false) ∧ ∀ c, q.space c = false → u.count c = t.count c)
/-- The dict of a tuple as `_normalized_cookie_tuples` makes it -/
def Typed (std : List (T × Val)) : Prop :=
  (∀ k ∈ [cs "domain", cs "path"], ∀ v, dget std k = some v → ∃ t, v = .text t) ∧ (∀ v, dget std (cs "port") = some v → v = .missing ∨ ∃ t, v = .text t) ∧
  (∀ v, dget std (cs "version") = some v → (∃ t, v = .text t) ∨ ∃ n, v = .num n) ∧ ∀ v, dget std (cs "expires") = some v → ∃ n, v = .num n
/-- The cookie of a tuple, and the call of `clear`: none for a bad version; if the time of expiry is not after
now, no cookie, and the one with this domain, path and name is cleared; else the cookie, with discard set if
there is no time of expiry. -/
def Cookie (w : Wt) (q : Rq) (t : Tup) (r : Option Ck × Option (T × T × T)) : Prop :=
  ((¬∃ v, Version w t.2.2.1 v) ∧ r = (none, none)) ∨
  ∃ v path pg dom dg dot port sg, Version w t.2.2.1 v ∧ Path q t.2.2.1 v path pg ∧ Domain q t.2.2.1 dom dg dot ∧ Port q t.2.2.1 port sg ∧
    ((∃ n, dget t.2.2.1 (cs "expires") = some (.num n) ∧ n ≤ w.now ∧ r = (none, some (dom, path, t.1))) ∨
     ∃ c, r = (some c, none) ∧ c.version = v ∧ c.name = t.1 ∧ c.value = t.2.1 ∧ c.rest = t.2.2.2 ∧ c.path = path ∧ c.pathSpecified = pg ∧ c.domain = dom ∧ c.domainSpecified = dg ∧
      c.domainInitialDot = dot ∧ c.port = port ∧ c.portSpecified = sg ∧ c.secure = (dget t.2.2.1 (cs "secure")).getD (.num 0) ∧ c.comment = (dget t.2.2.1 (cs "comment")).getD .missing ∧
      c.commentUrl = (dget t.2.2.1 (cs "commenturl")).getD .missing ∧
      ((dget t.2.2.1 (cs "expires") = none ∧ c.expires = none ∧ c.discard = .yes) ∨
       ∃ n, dget t.2.2.1 (cs "expires") = some (.num n) ∧ w.now < n ∧ c.expires = some n ∧ c.discard = (dget t.2.2.1 (cs "discard")).getD (.num 0)))
/-- **`_cookie_from_cookie_tuple`** -/
def CookieSpec (F : Wt → Rq → Tup → Option Ck × Option (T × T × T)) : Prop := ∀ w q t, Typed t.2.2.1 → Cookie w q t (F w q t)
/-- A set of pairs as the two parsers of the headers give it -/
def Parsed (w : Wt) (ps : List (T × Val)) : Prop := ∀ p ∈ ps,
  (norm w p.1 ∈ [cs "domain", cs "path", cs "port"] → p.2 = .missing ∨ ∃ t, p.2 = .text t) ∧ (norm w p.1 = cs "version" → p.2 = .missing ∨ (∃ t, p.2 = .text t) ∨ ∃ n, p.2 = .num n) ∧
  (norm w p.1 = cs "expires" → p.2 = .missing ∨ ∃ n, p.2 = .num n)
/-- **`_cookies_from_attrs_set`**: each set gives, by itself, no cookie or one, and at most one call of `clear`,
as `One` and `Cookie` say; the cookies and the calls are in the order of the sets. TypeError, before any call, if
a set `Raises`. -/
def CookiesSpec (F : Wt → Rq → List ((T × Val) × List (T × Val)) → Except V (List Ck × List (T × T × T))) : Prop :=
  ∀ w q l, (∀ c ∈ l, Parsed w c.2) →
    ((∃ c ∈ l, Raises w c.2) → F w q l = .error typeErr) ∧
    ((¬∃ c ∈ l, Raises w c.2) → ∃ rs : List (Option Ck × Option (T × T × T)), All2 (fun c r => ∃ t, One w c t ∧ match t with | none => r = (none, none) | some t => Cookie w q t r) l rs ∧
      F w q l = .ok (rs.filterMap Prod.fst, rs.filterMap Prod.snd))

theorem rfind_none {c : Nat} {t : T} (h : rfind c t = none) : c ∉ t := by
  induction t with
  | nil => simp
  | cons x r ih =>
    unfold rfind at h
    cases e : rfind c r with
    | some i => rw [e] at h; cases h
    | none =>
      rw [e] at h; dsimp only at h
      by_cases e2 : x = c
      · rw [if_pos e2] at h; cases h
      · simp [ih e, Ne.symm e2]
theorem rfind_some {c : Nat} {t : T} {i : Nat} (h : rfind c t = some i) : ∃ a b, t = a ++ c :: b ∧ c ∉ b ∧ a.length = i := by
  induction t generalizing i with
  | nil => cases h
  | cons x r ih =>
    unfold rfind at h
    cases e : rfind c r with
    | some j =>
      rw [e] at h; injection h with h; subst h
      obtain ⟨a, b, rfl, h2, rfl⟩ := ih e
      exact ⟨x :: a, b, rfl, h2, rfl⟩
    | none =>
      rw [e] at h; dsimp only at h
      by_cases e2 : x = c
      · rw [if_pos e2] at h; injection h with h; subst h e2; exact ⟨[], r, rfl, rfind_none e, rfl⟩
      · rw [if_neg e2] at h; cases h

theorem path_ok (q : Rq) (std : List (T × Val)) (v : Option Int) (h : ∀ v, dget std (cs "path") = some v → ∃ t, v = .text t) :
    ∀ x : T × Bool, x = (if (dget std (cs "path")).isSome ∧ dget std (cs "path") ≠ some (.text []) then (q.escape (textV ((dget std (cs "path")).getD .missing)), true)
      else
        let p := match rfind 47 q.path with
          | some i => if v = some 0 then q.path.take i else q.path.take (i + 1)
          | none => q.path
        (if p.length = 0 then [47] else p, false)) → Path q std v x.1 x.2 := by
  rintro x rfl
  by_cases c : (dget std (cs "path")).isSome ∧ dget std (cs "path") ≠ some (.text [])
  · rw [if_pos c]
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 c.1
    obtain ⟨t, rfl⟩ := h u hu
    exact .inl ⟨rfl, t, fun e => c.2 (by rw [hu, e]), hu, by rw [hu]; rfl⟩
  · rw [if_neg c]
    refine .inr ⟨rfl, ?_, ?_⟩
    · cases e : dget std (cs "path") with
      | none => exact .inl rfl
      | some u => rw [e] at c; simp only [Option.isSome_some, true_and, Classical.not_not, ne_eq] at c; exact .inr c
    · cases e : rfind 47 q.path with
      | none => refine .inl ⟨rfind_none e, ?_⟩; dsimp only; simp only [List.length_eq_zero_iff]
      | some i =>
        obtain ⟨a, b, h1, h2, h3⟩ := rfind_some e
        refine .inr ⟨a, b, h1, h2, ?_⟩
        dsimp only
        subst h3
        have t1 : q.path.take a.length = a := by rw [h1]; simp
        have t2 : q.path.take (a.length + 1) = a ++ [47] := by rw [h1, show a ++ 47 :: b = (a ++ [47]) ++ b by simp, show a.length + 1 = (a ++ [47]).length by simp, List.take_left]
        simp only [t1, t2]
        by_cases c0 : v = some 0
        · simp only [if_pos c0, c0, true_and, List.length_eq_zero_iff]; by_cases ha : a = [] <;> simp [ha]
        · simp [c0]
theorem domain_ok (q : Rq) (std : List (T × Val)) (h : ∀ v, dget std (cs "domain") = some v → ∃ t, v = .text t) :
    Domain q std (match dget std (cs "domain") with | none => q.erhn | some d => if startsDot (textV d) then textV d else 46 :: textV d) (dget std (cs "domain")).isSome
      ((dget std (cs "domain")).isSome && startsDot (textV ((dget std (cs "domain")).getD .missing))) := by
  cases e : dget std (cs "domain") with
  | none => exact .inl ⟨rfl, rfl, e, rfl⟩
  | some v =>
    obtain ⟨t, rfl⟩ := h v e
    refine .inr ⟨rfl, ?_⟩
    show ∃ t', (if startsDot t then t else 46 :: t) = 46 :: t' ∧ _
    cases c : startsDot t with
    | true =>
      cases t with
      | nil => cases c
      | cons x r =>
        have : x = 46 := by simpa [startsDot] using c
        subst this
        exact ⟨r, rfl, .inl ⟨by simp [textV, c], by simpa [textV, startsDot] using e⟩⟩
    | false => exact ⟨t, rfl, .inr ⟨by simp [textV, c], e, fun r hr => by subst hr; cases c⟩⟩
theorem port_ok (q : Rq) (std : List (T × Val)) (h : ∀ v, dget std (cs "port") = some v → v = .missing ∨ ∃ t, v = .text t) :
    ∀ x : Val × Bool, x = (match dget std (cs "port") with
      | some .missing => (q.port, false)
      | some p => (.text ((textV p).filter fun c => !q.space c), true)
      | none => (.missing, false)) → Port q std x.1 x.2 := by
  rintro x rfl
  cases e : dget std (cs "port") with
  | none => exact .inl ⟨rfl, .inl ⟨e, rfl⟩⟩
  | some v =>
    rcases h v e with rfl | ⟨t, rfl⟩
    · exact .inl ⟨rfl, .inr ⟨e, rfl⟩⟩
    · exact .inr ⟨rfl, t, _, e, rfl, List.filter_sublist, fun c hc => by simpa using (List.mem_filter.1 hc).2, fun c hc => List.count_filter (by simp [hc])⟩

theorem cookie_spec : CookieSpec cookieFrom := by
  rintro w q ⟨name, value, std, rest⟩ ⟨t1, t2, t3, t4⟩
  dsimp only at t1 t2 t3 t4
  -- the version
  have hv : ∀ x : Option (Option Int), x = (match dget std (cs "version") with
    | some (.text t) => match w.toInt t with
      | none => none
      | some n => if n < 0 then none else some (some n)
    | some (.num n) => if n < 0 then none else some (some n)
    | some .yes => some (some 1)
    | _ => some none) → (x = none ∧ ¬∃ v, Version w std v) ∨ ∃ v, x = some v ∧ Version w std v := by
    rintro x rfl
    cases e : dget std (cs "version") with
    | none => exact .inr ⟨none, rfl, .inl ⟨e, rfl⟩⟩
    | some v =>
      rcases t3 v e with ⟨t, rfl⟩ | ⟨n, rfl⟩
      · dsimp only
        cases e2 : w.toInt t with
        | none => refine .inl ⟨rfl, ?_⟩; rintro ⟨v, ⟨h, _⟩ | ⟨n, _, _, h | ⟨u, h, h2⟩⟩⟩ <;> rw [e] at h <;> simp at h; subst h; rw [e2] at h2; cases h2
        | some n =>
          dsimp only
          by_cases c : n < 0
          · rw [if_pos c]; refine .inl ⟨rfl, ?_⟩; rintro ⟨v, ⟨h, _⟩ | ⟨m, _, h3, h | ⟨u, h, h2⟩⟩⟩ <;> rw [e] at h <;> simp at h; subst h; rw [e2] at h2; injection h2 with h2; omega
          · rw [if_neg c]; exact .inr ⟨some n, rfl, .inr ⟨n, rfl, by omega, .inr ⟨t, e, e2⟩⟩⟩
      · dsimp only
        by_cases c : n < 0
        · rw [if_pos c]; refine .inl ⟨rfl, ?_⟩; rintro ⟨v, ⟨h, _⟩ | ⟨m, _, h3, h | ⟨u, h, h2⟩⟩⟩ <;> rw [e] at h <;> simp at h; omega
        · rw [if_neg c]; exact .inr ⟨some n, rfl, .inr ⟨n, rfl, by omega, .inl e⟩⟩
  unfold cookieFrom
  dsimp only
  rcases hv _ rfl with ⟨h1, h2⟩ | ⟨v, h1, h2⟩
  · rw [h1]; exact .inl ⟨h2, rfl⟩
  · rw [h1]; dsimp only
    have p1 := path_ok q std v (t1 _ (by simp)) _ rfl
    have p2 := domain_ok q std (t1 _ (by simp))
    have p3 := port_ok q std t2 _ rfl
    refine .inr ⟨v, _, _, _, _, _, _, _, h2, p1, p2, p3, ?_⟩
    cases e : dget std (cs "expires") with
    | none => exact .inr ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    | some x =>
      obtain ⟨n, rfl⟩ := t4 x e
      dsimp only
      by_cases c : n ≤ w.now
      · rw [if_pos c]; exact .inl ⟨n, rfl, c, rfl⟩
      · rw [if_neg c]; exact .inr ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inr ⟨n, rfl, by omega, rfl, rfl⟩⟩

theorem firstOf_some {w : Wt} {ps : List (T × Val)} {k : T} {v : Val} (h : firstOf w ps k = some v) : ∃ p ∈ ps, norm w p.1 = k ∧ p.2 = v := by
  unfold firstOf at h
  cases e : ps.find? fun p => norm w p.1 == k with
  | none => rw [e] at h; cases h
  | some p => rw [e] at h; injection h with h; exact ⟨p, List.mem_of_find?_eq_some e, by simpa using List.find?_some e, h⟩
theorem firstOf_split {w : Wt} {ps : List (T × Val)} {k : T} {v : Val} (h : firstOf w ps k = some v) : ∃ a p b, ps = a ++ p :: b ∧ norm w p.1 = k ∧ p.2 = v ∧ ∀ q ∈ a, norm w q.1 ≠ k := by
  unfold firstOf at h
  cases e : ps.find? fun p => norm w p.1 == k with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h; injection h with h
    obtain ⟨h1, a, b, h2, h3⟩ := List.find?_eq_some_iff_append.1 e
    exact ⟨a, p, b, h2, by simpa using h1, h, fun q hq => by simpa using h3 q hq⟩
/-- The tuples have the types that the next function needs. -/
theorem typed_of {w : Wt} {c : (T × Val) × List (T × Val)} {t : Tup} (hp : Parsed w c.2) (h : One w c (some t)) : Typed t.2.2.1 := by
  rcases h with ⟨_, h⟩ | ⟨nf, std, rest, h, R⟩
  · cases h
  · injection h with h; subst h
    dsimp only
    have nomiss : ∀ k ∈ [cs "domain", cs "version", cs "path"], firstOf w c.2 k ≠ some .missing := fun k hk h => by
      obtain ⟨a, p, b, h1, h2, h3, h4⟩ := firstOf_split h
      exact nf ⟨a, p, b, h1, .inl ⟨by rw [h2]; simpa using hk, h3, by rw [h2]; exact h4⟩⟩
    refine ⟨fun k hk v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · rcases List.mem_cons.1 hk with rfl | hk
      · rw [R.domain] at hv
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hv
        obtain ⟨p, h1, h2, h3⟩ := firstOf_some hu
        rcases (hp p h1).1 (by simp [h2]) with h | ⟨t, h⟩
        · exact absurd (hu.trans (by rw [← h3, h])) (nomiss _ (by simp))
        · rw [← h3, h]; exact ⟨_, rfl⟩
      · rw [List.mem_singleton] at hk; subst hk
        rw [R.value _ (by simp)] at hv
        obtain ⟨p, h1, h2, h3⟩ := firstOf_some hv
        rcases (hp p h1).1 (by simp [h2]) with h | ⟨t, h⟩
        · exact absurd (hv.trans (by rw [← h3, h])) (nomiss _ (by simp))
        · exact ⟨t, by rw [← h3, h]⟩
    · rw [R.value _ (by simp)] at hv
      obtain ⟨p, h1, h2, h3⟩ := firstOf_some hv
      rw [← h3]; exact (hp p h1).1 (by simp [h2])
    · rw [R.value _ (by simp)] at hv
      obtain ⟨p, h1, h2, h3⟩ := firstOf_some hv
      rcases (hp p h1).2.1 h2 with h | h
      · exact absurd (hv.trans (by rw [← h3, h])) (nomiss _ (by simp))
      · rw [← h3]; exact h
    · rw [R.expires] at hv
      cases e : lastOf w c.2 (cs "max-age") with
      | some x => rw [e] at hv; injection hv with hv; exact ⟨_, hv.symm⟩
      | none =>
        rw [e] at hv
        obtain ⟨p, h1, h2, h3⟩ := firstOf_some hv
        obtain ⟨h4, h5⟩ := List.mem_filter.1 h1
        rcases (hp p h4).2.2 h2 with h | h
        · simp [h] at h5
        · rw [← h3]; exact h

theorem cookies_spec : CookiesSpec cookiesFrom := by
  intro w q l hl
  obtain ⟨h1, h2⟩ := norm_spec w l fun c hc p hp e => (hl c hc p hp).1 (by simp [e])
  constructor
  · intro h; unfold cookiesFrom; rw [h1 h]; rfl
  · intro h
    obtain ⟨rs, h3, h4⟩ := h2 h
    unfold cookiesFrom; rw [h4]
    have fold : ∀ (ts : List Tup) (a : List Ck × List (T × T × T)), ts.foldl (fun acc tup =>
        let r := cookieFrom w q tup
        (match r.1 with | some c => acc.1 ++ [c] | none => acc.1, match r.2 with | some c => acc.2 ++ [c] | none => acc.2)) a =
        (a.1 ++ (ts.map (cookieFrom w q)).filterMap Prod.fst, a.2 ++ (ts.map (cookieFrom w q)).filterMap Prod.snd) := by
      intro ts; induction ts with
      | nil => intro a; simp
      | cons t ts ih =>
        intro a; rw [List.foldl_cons, ih, List.map_cons, List.filterMap_cons, List.filterMap_cons]
        dsimp only
        cases (cookieFrom w q t).1 <;> cases (cookieFrom w q t).2 <;> simp
    refine ⟨rs.map fun t => match t with | none => (none, none) | some t => cookieFrom w q t, ?_, ?_⟩
    · clear h1 h2 h4 h fold
      induction h3 with
      | nil => exact .nil
      | @cons c t l rs hc _ ih =>
        refine .cons ⟨t, hc, ?_⟩ (ih fun c hc => hl c (by simp [hc]))
        cases t with
        | none => rfl
        | some t => exact cookie_spec w q t (typed_of (hl c (by simp)) hc)
    · show Except.ok (List.foldl _ _ _) = _
      rw [fold]; congr 1
      clear h3 h4 h1 h2
      induction rs with
      | nil => rfl
      | cons t rs ih =>
        simp only [List.nil_append, Prod.mk.injEq] at ih
        cases t with
        | none => simpa using ih
        | some t => simp only [List.filterMap_cons, id, List.map_cons, List.nil_append]; rw [ih.1, ih.2]

end PyLean.CoreLibs.ValMod.Jt
