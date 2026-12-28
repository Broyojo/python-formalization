import PyLean.CoreLibs.ValMod.Iter
import PyLean.CoreLibs.ValMod.HostLaws
import PyLean.CoreLibs.NetMod.CjPolicy
import PyLean.TextLibs.UrlFinishQuery
import PyLean.TextLibs.UrlLegacy

/-!
The answers of DefaultCookiePolicy (Lib/http/cookiejar.py) for actual cookies, requests and settings.
-/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-- The settings, of type bool but for `strict_ns_domain`, a sum of the flags 1, 2 and 4, and the two lists -/
structure Pol where
  netscape : Bool
  rfc2965 : Bool
  rfcUnverifiable : Bool
  nsUnverifiable : Bool
  dollar : Bool
  nsPath : Bool
  nsDomain : Nat
  blocked : List T
  allowed : Option (List T)
structure Ck where
  version : Option Int
  name : T
  value : T
  port : Option T
  portSpec : Bool
  domain : T
  domainSpec : Bool
  path : T
  pathSpec : Bool
def Pol.v (p : Pol) : V := .obj "DefaultCookiePolicy" [("netscape", .bool p.netscape), ("rfc2965", .bool p.rfc2965), ("strict_rfc2965_unverifiable", .bool p.rfcUnverifiable), ("strict_ns_unverifiable", .bool p.nsUnverifiable),
  ("strict_ns_set_initial_dollar", .bool p.dollar), ("strict_ns_set_path", .bool p.nsPath), ("strict_ns_domain", .int p.nsDomain), ("_blocked_domains", .tup (p.blocked.map .str)),
  ("_allowed_domains", match p.allowed with | some l => .tup (l.map .str) | none => .none), ("DomainStrictNoDots", .int 1), ("DomainStrictNonDomain", .int 2), ("DomainRFC2965Match", .int 4)]
def strO : Option T → V | some t => .str t | none => .none
def Ck.v (c : Ck) : V := .obj "Cookie" [("version", match c.version with | some n => .int n | none => .none), ("name", .str c.name), ("value", .str c.value), ("port", strO c.port), ("port_specified", .bool c.portSpec),
  ("domain", .str c.domain), ("domain_specified", .bool c.domainSpec), ("path", .str c.path), ("path_specified", .bool c.pathSpec)]
/-- A request and its attribute `unverifiable` -/
def reqV (r : Req) (u : Bool) : V := .obj "Req" [("req", r.v), ("unverifiable", .bool u)]

section
variable (nf : T → T) (ip : T → Option Bool)
/-- `_debug` prints nothing while cookiejar.debug is false; the functions of requests and hosts are the bodies of their own statements. -/
def polT (n : String) (a : List V) : Option M1 := match n, a with
  | "_debug(_)", [_] => some (pure .none)
  | "_debug(_, _)", [_, _] => some (pure .none)
  | "_debug(_, _, _)", [_, _, _] => some (pure .none)
  | "is_third_party(_)", [.obj "Req" [(_, r), _]] => some (isThirdParty (W3 nf ip) r)
  | "request_path(_)", [.obj "Req" [(_, r), _]] => some (requestPath (W2 nf ip) r)
  | "request_port(_)", [.obj "Req" [(_, r), _]] => some (requestPort (W2 nf ip) r)
  | "eff_request_host(_)", [.obj "Req" [(_, r), _]] => some (effRequestHost (W3 nf ip) r)
  | "user_domain_match(_, _)", [a, b] => some (userDomainMatch W1 (a, b))
  | "domain_match(_, _)", [a, b] => some (domainMatch W1 (a, b))
  | "_[_:_]", [.str t, .int i, .int j] => some (pure (.str ((t.take j.toNat).drop i.toNat)))
  | "_.split(_)", [.str t, .str s] => some (pure (.lst ((TextLibs.Url.splitOn s t).map .str)))
  | "_ & _", [.int a, .int b] => some (pure (.int (a.toNat &&& b.toNat : Nat)))
  | "int(_)", [.str t] => some (intV t)
  | "str(_)", [.str t] => some (pure (.str t))
  | _, _ => none
table polT
abbrev Wpol : World St V := vI (also (polT nf ip) txt) cmps
def polFns (k : Nat) (n : String) (a : List V) : Option M1 := match n, a with
  | "_.path_return_ok(_, _)", [p, x, r] => some (dpPathReturnOk (Wpol nf ip) (p, x, r))
  | "_.is_blocked(_)", [p@(.obj _ _), x] => some (dpIsBlocked (Wpol nf ip) k (p, x))
  | "_.is_not_allowed(_)", [p@(.obj _ _), x] => some (dpIsNotAllowed (Wpol nf ip) k (p, x))
  | _, _ => none
table polFns
abbrev Wpo2 (k : Nat) : World St V := vI (also (polFns nf ip k) (also (polT nf ip) txt)) cmps

/-! ### The specifications -/

/-- Version 0 is that of Netscape, a greater one that of RFC 2965; each needs its switch. None and negative ones are refused. -/
def VersionOk (p : Pol) (v : Option Int) : Prop := (v = some 0 ∧ p.netscape = true) ∨ ∃ n, v = some n ∧ 0 < n ∧ p.rfc2965 = true
instance (p : Pol) (v : Option Int) : Decidable (VersionOk p v) := match v with
  | none => isFalse (by simp [VersionOk])
  | some n => decidable_of_iff ((n = 0 ∧ p.netscape = true) ∨ (0 < n ∧ p.rfc2965 = true)) (by simp [VersionOk])
/-- A third party whose request is unverifiable must not set or get a cookie, if the switch for its version is on. -/
def VerifOk (p : Pol) (v : Int) (unverifiable third : Bool) : Prop := unverifiable = true → third = true → (v = 0 → p.nsUnverifiable = false) ∧ (0 < v → p.rfcUnverifiable = false)
instance (p : Pol) (v : Int) (a b : Bool) : Decidable (VerifOk p v a b) := by unfold VerifOk; infer_instance
def NameOk (p : Pol) (v : Int) (name : T) : Prop := v = 0 → p.dollar = true → name.head? ≠ some 36
instance (p : Pol) (v : Int) (a : T) : Decidable (NameOk p v a) := by unfold NameOk; infer_instance
/-- RFC 6265, 5.1.4: the paths are equal, or `path` is in front of the other and ends with a slash or is followed by one. -/
def PathMatch (req path : T) : Prop := req = path ∨ ∃ r, req = path ++ r ∧ (path.getLast? = some 47 ∨ r.head? = some 47)
/-- The third party of a request, as isThirdParty_v has it -/
def thirdOf (r : Req) : Bool := decide ¬Matches (fun t => decide (EndsNum 46 t)) (lower (hostOf r)) (lower (reachOf r.origin))

/-- The outcome `v`; no attribute is set. -/
def Gives (f : M1) (v : V) : Prop := ∀ s, ∃ c, f s = (.ok v, { s with cells := s.cells ++ c })
theorem gives_pure {f : M1} {v : V} (h : ∀ s, f s = (.ok v, s)) : Gives f v := fun s => ⟨[], by rw [h]; simp⟩

theorem setOkVersion_v (p : Pol) (c : Ck) (r : V) : Gives (dpSetOkVersion (Wpol nf ip) (p.v, c.v, r)) (.bool (decide (VersionOk p c.version))) := gives_pure fun s => by
  unfold dpSetOkVersion Pol.v Ck.v
  cases h : c.version with
  | none => run []; simp [VersionOk]
  | some n =>
    run []
    by_cases h1 : n < 0
    · simp [h1, VersionOk, show ¬n = 0 by omega, show ¬0 < n by omega, pure_run]
    · by_cases h2 : 0 < n
      · have h3 : ¬n = 0 := by omega
        cases h4 : p.rfc2965 <;> simp [h1, h2, h3, h4, VersionOk, pure_run]
      · have h3 : n = 0 := by omega
        subst h3
        cases h4 : p.netscape <;> simp [h4, VersionOk, pure_run]
theorem returnOkVersion_v (p : Pol) (c : Ck) (r : V) (n : Int) (hn : c.version = some n) : Gives (dpReturnOkVersion (Wpol nf ip) (p.v, c.v, r)) (.bool (decide (VersionOk p c.version))) := gives_pure fun s => by
  unfold dpReturnOkVersion Pol.v Ck.v
  rw [hn]
  run []
  by_cases h1 : n < 0
  · simp [h1, VersionOk, show ¬n = 0 by omega, show ¬0 < n by omega, pure_run]
  · by_cases h2 : 0 < n
    · have h3 : ¬n = 0 := by omega
      cases h4 : p.rfc2965 <;> simp [h1, h2, h3, h4, VersionOk, pure_run]
    · have h3 : n = 0 := by omega
      subst h3
      cases h4 : p.netscape <;> simp [h4, VersionOk, pure_run]

theorem verif_dec (p : Pol) (n : Int) (u w : Bool) : decide (VerifOk p n u w) = !(u && w && ((decide (n = 0) && p.nsUnverifiable) || (decide (0 < n) && p.rfcUnverifiable))) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold VerifOk
  by_cases h2 : 0 < n
  · have h3 : ¬n = 0 := by omega
    cases u <;> cases w <;> cases p.rfcUnverifiable <;> simp [h2, h3]
  · by_cases h3 : n = 0
    · subst h3; cases u <;> cases w <;> cases p.nsUnverifiable <;> simp
    · cases u <;> cases w <;> simp [h2, h3]
theorem setOkVerif_v (p : Pol) (c : Ck) (r : Req) (u : Bool) (n : Int) (hn : c.version = some n) (hr : refused nf ip r.url = none) :
    Gives (dpSetOkVerif (Wpol nf ip) (p.v, c.v, reqV r u)) (.bool (decide (VerifOk p n u (thirdOf r)))) := gives_pure fun s => by
  have ht := isThirdParty_v nf ip s r
  rw [hr] at ht
  have ht : isThirdParty (W3 nf ip) r.v s = (.ok (.bool (thirdOf r)), s) := ht
  rw [verif_dec]
  unfold dpSetOkVerif Pol.v Ck.v reqV
  rw [hn]
  run [ht]
  generalize thirdOf r = w
  generalize p.rfcUnverifiable = a
  generalize p.nsUnverifiable = b
  by_cases h2 : 0 < n
  · have h3 : ¬n = 0 := by omega
    cases u <;> cases w <;> cases a <;> simp [h2, h3, pure_run, sumE]
  · by_cases h3 : n = 0
    · subst h3; cases u <;> cases w <;> cases b <;> simp [pure_run, sumE]
    · cases u <;> cases w <;> simp [h2, h3, pure_run, sumE]
theorem returnOkVerif_v (p : Pol) (c : Ck) (r : Req) (u : Bool) (n : Int) (hn : c.version = some n) (hr : refused nf ip r.url = none) :
    Gives (dpReturnOkVerif (Wpol nf ip) (p.v, c.v, reqV r u)) (.bool (decide (VerifOk p n u (thirdOf r)))) := setOkVerif_v nf ip p c r u n hn hr
theorem name_dec (p : Pol) (n : Int) (t : T) : decide (NameOk p n t) = !(decide (n = 0) && p.dollar && decide (t.head? = some 36)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold NameOk
  by_cases h3 : n = 0 <;> cases p.dollar <;> by_cases h5 : t.head? = some 36 <;> simp [h3, h5]
theorem setOkName_v (p : Pol) (c : Ck) (r : V) (n : Int) (hn : c.version = some n) : Gives (dpSetOkName (Wpol nf ip) (p.v, c.v, r)) (.bool (decide (NameOk p n c.name))) := gives_pure fun s => by
  rw [name_dec]
  unfold dpSetOkName Pol.v Ck.v
  rw [hn]
  run [show cs "$" = [36] from rfl, isPre1]
  generalize p.dollar = a
  by_cases h3 : n = 0
  · cases a <;> by_cases h5 : c.name.head? = some 36 <;> simp [h3, h5, pure_run]
  · simp [h3, pure_run]
/-- The path of a request, as requestPath_v has it -/
def reqPath (r : Req) : T := slashed (escaped (utf8 (pathOf r.url)))
instance (a b : T) : Decidable (PathMatch a b) :=
  decidable_of_iff (a = b ∨ (b.isPrefixOf a = true ∧ (b.getLast? = some 47 ∨ (a.drop b.length).head? = some 47))) (by
    unfold PathMatch
    refine or_congr Iff.rfl ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨r, h1, h2⟩ => ?_⟩
    · obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 h1
      exact ⟨r, rfl, by simpa using h2⟩
    · subst h1; exact ⟨List.isPrefixOf_iff_prefix.2 ⟨r, rfl⟩, by simpa using h2⟩)
theorem suf1 (t : T) (c : Nat) : [c].isSuffixOf t = decide (t.getLast? = some c) := isSuf1 c t
theorem pathReturnOk_v (p : V) (path : T) (r : Req) (u : Bool) (hr : refused nf ip r.url = none) (hc : Clean (pathOf r.url)) :
    Gives (dpPathReturnOk (Wpol nf ip) (p, .str path, reqV r u)) (.bool (decide (PathMatch (reqPath r) path))) := gives_pure fun s => by
  have ht := requestPath_v nf ip s r hc
  rw [hr] at ht
  unfold dpPathReturnOk reqV
  run [ht, show cs "/" = [47] from rfl, isSuf1]
  change _ = (Except.ok (V.bool (decide (PathMatch (slashed (escaped (utf8 (pathOf r.url)))) path))), s)
  generalize slashed (escaped (utf8 (pathOf r.url))) = q
  have hs : ((q.take ((path.length : Int) + 1).toNat).drop (path.length : Int).toNat == [47]) = decide ((q.drop path.length).head? = some 47) := by
    rw [show ((path.length : Int) + 1).toNat = path.length + 1 by omega, Int.toNat_natCast, ← List.take_drop]
    cases q.drop path.length with
    | nil => rfl
    | cons x r => by_cases h : x = 47
                  · subst h; simp
                  · simp [h]
  have hd : decide (PathMatch q path) = (q == path || (path.isPrefixOf q && (decide (path.getLast? = some 47) || decide ((q.drop path.length).head? = some 47)))) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    unfold PathMatch
    refine or_congr Iff.rfl ⟨fun ⟨r, h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · subst h1; exact ⟨List.isPrefixOf_iff_prefix.2 ⟨r, rfl⟩, by simpa using h2⟩
    · obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 h1
      exact ⟨r, rfl, by simpa using h2⟩
  rw [hd]
  try rw [hs]
  generalize decide ((q.drop path.length).head? = some 47) = a
  generalize decide (path.getLast? = some 47) = b
  generalize path.isPrefixOf q = c
  cases h : q == path <;> cases a <;> cases b <;> cases c <;> simp [pure_run]
theorem setOkPath_v (k : Nat) (p : Pol) (c : Ck) (r : Req) (u : Bool) (n : Int) (hn : c.version = some n) (hr : refused nf ip r.url = none) (hc : Clean (pathOf r.url)) :
    Gives (dpSetOkPath (Wpo2 nf ip k) (p.v, c.v, reqV r u)) (.bool (decide (c.pathSpec = true → (0 < n ∨ (n = 0 ∧ p.nsPath = true)) → PathMatch (reqPath r) c.path))) := fun s => by
  have ht := requestPath_v nf ip s r hc
  rw [hr] at ht
  obtain ⟨cc, hp⟩ := pathReturnOk_v nf ip p.v c.path r u hr hc s
  have hd : decide (c.pathSpec = true → (0 < n ∨ (n = 0 ∧ p.nsPath = true)) → PathMatch (reqPath r) c.path) = !(c.pathSpec && (decide (0 < n) || (decide (n = 0) && p.nsPath)) && !decide (PathMatch (reqPath r) c.path)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    by_cases h1 : PathMatch (reqPath r) c.path <;> by_cases h2 : 0 < n <;> by_cases h3 : n = 0 <;> cases c.pathSpec <;> cases p.nsPath <;> simp [h1, h2, h3]
  rw [hd]
  generalize hw : decide (PathMatch (reqPath r) c.path) = w at *
  refine ⟨if c.pathSpec && (decide (0 < n) || (decide (n = 0) && p.nsPath)) then cc else [], ?_⟩
  unfold dpSetOkPath
  have e1 : attrI "path_specified" c.v = pure (.bool c.pathSpec) := rfl
  have e2 : attrI "version" c.v = pure (.int n) := by unfold Ck.v; rw [hn]; rfl
  have e3 : attrI "strict_ns_set_path" p.v = pure (.bool p.nsPath) := rfl
  have e4 : attrI "path" c.v = pure (.str c.path) := rfl
  have e5 : (also iterT (also (polFns nf ip k) (also (polT nf ip) txt))) "request_path(_)" [reqV r u] = some (requestPath (W2 nf ip) r.v) := rfl
  have e6 : (also iterT (also (polFns nf ip k) (also (polT nf ip) txt))) "_.path_return_ok(_, _)" [p.v, .str c.path, reqV r u] = some (dpPathReturnOk (Wpol nf ip) (p.v, .str c.path, reqV r u)) := rfl
  simp only [vrun, ↓e1, ↓e2, ↓e3, ↓e4, ↓e5, ↓e6]
  cases h1 : c.pathSpec
  · run []; simp [sumE, pure_run]
  · cases h4 : p.nsPath <;> cases w <;> by_cases h2 : 0 < n <;> by_cases h3 : n = 0 <;> first | (exfalso; omega) | (run2 [ht, hp, h2, h3, decide_true, decide_false]; simp [sumE, pure_run, h2, h3, hp, truthV])

/-! ### Lists of domains and ports -/

theorem loop_any {γ : Type} (q : V → Bool) (c : γ) (fin : Unit → γ) (l : List V) : loopR (fun _ x => if q x then .inr c else .inl ()) fin l () = if l.any q then c else fin () := by
  induction l with
  | nil => rfl
  | cons x r ih => unfold loopR; cases h : q x <;> simp [h, ih]
def umV (d : T) (x : V) : Bool := match x with | .str b => decide (UserMatches (lower d) (lower b)) | _ => false
theorem isBlocked_v (p : Pol) (d : T) (n : Nat) (hl : p.blocked.length < n) : Gives (dpIsBlocked (Wpol nf ip) n (p.v, .str d)) (.bool (decide (∃ b ∈ p.blocked, UserMatches (lower d) (lower b)))) := fun s => by
  apply Exists.intro
  unfold dpIsBlocked
  have e1 : attrI "_blocked_domains" p.v = pure (.tup (p.blocked.map .str)) := rfl
  simp only [vrun, ↓e1]
  run []
  rw [over_run (step := fun _ x => if umV d x then .inr (.inr (.bool true)) else .inl ()) n _ _ rfl (by simpa using hl) _ _ _ (by
        intro b x hx s
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
        run [userDomainMatch_v, umV]
        by_cases hu : UserMatches (lower d) (lower t) <;> simp [hu, pure_run])]
  rw [loop_any]
  have ha : (p.blocked.map V.str).any (umV d) = decide (∃ b ∈ p.blocked, UserMatches (lower d) (lower b)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_map, List.any_eq_true]; simp [umV]
  rw [ha]
  by_cases hu : ∃ b ∈ p.blocked, UserMatches (lower d) (lower b) <;> simp only [hu, decide_true, decide_false, ite_true] <;> rfl
theorem isNotAllowed_v (p : Pol) (d : T) (n : Nat) (hl : ∀ l, p.allowed = some l → l.length < n) :
    Gives (dpIsNotAllowed (Wpol nf ip) n (p.v, .str d)) (.bool (decide (∃ l, p.allowed = some l ∧ ∀ b ∈ l, ¬UserMatches (lower d) (lower b)))) := fun s => by
  unfold dpIsNotAllowed
  cases h : p.allowed with
  | none =>
    have e1 : attrI "_allowed_domains" p.v = pure .none := by unfold Pol.v; rw [h]; rfl
    refine ⟨[], ?_⟩
    simp only [vrun, ↓e1]
    run []
    simp [isNoneV, pure_run]
  | some l =>
    have e1 : attrI "_allowed_domains" p.v = pure (.tup (l.map .str)) := by unfold Pol.v; rw [h]; rfl
    apply Exists.intro
    simp only [vrun, ↓e1]
    run [isNoneV]
    rw [over_run (step := fun _ x => if umV d x then .inr (.inr (.bool false)) else .inl ()) n _ _ rfl (by simpa using hl l h) _ _ _ (by
          intro b x hx s
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
          run [userDomainMatch_v, umV]
          by_cases hu : UserMatches (lower d) (lower t) <;> simp [hu, pure_run])]
    rw [loop_any]
    have ha : (l.map V.str).any (umV d) = !decide (∃ m, some l = some m ∧ ∀ b ∈ m, ¬UserMatches (lower d) (lower b)) := by
      rw [Bool.eq_iff_iff, List.any_map, List.any_eq_true]; simp [umV]
    rw [ha]
    by_cases hu : ∃ m, some l = some m ∧ ∀ b ∈ m, ¬UserMatches (lower d) (lower b) <;> simp only [hu, decide_true, decide_false, Bool.not_true, Bool.not_false, ite_true] <;> rfl

/-- The port of a request as a text; 80 also if what follows the colon is no number -/
def wantPort (r : Req) : T := if 58 ∈ r.host ∧ (HttpMod.intOfStr (r.host.dropWhile (· ≠ 58)).tail).isSome then (r.host.dropWhile (· ≠ 58)).tail else portText
/-- `x` is a field of the text `t`, whose fields are separated by `d`. -/
def Field (d : Nat) (x t : T) : Prop := d ∉ x ∧ ∃ a b : T, t = a ++ x ++ b ∧ (a = [] ∨ a.getLast? = some d) ∧ (b = [] ∨ b.head? = some d)
theorem joinWith_app (d : Nat) : ∀ {l m : List T}, l ≠ [] → m ≠ [] → TextLibs.Url.joinWith [d] (l ++ m) = TextLibs.Url.joinWith [d] l ++ [d] ++ TextLibs.Url.joinWith [d] m
  | [], _, h, _ => absurd rfl h
  | [x], [], _, h => absurd rfl h
  | [x], y :: m, _, _ => by simp [TextLibs.Url.joinWith]
  | x :: y :: l, m, _, h => by
    have := joinWith_app d (l := y :: l) (m := m) (by simp) h
    simp only [List.cons_append] at this ⊢
    simp only [TextLibs.Url.joinWith, this, List.append_assoc]
theorem mem_split (d : Nat) (x t : T) : x ∈ TextLibs.Url.splitOn [d] t ↔ Field d x t := by
  obtain ⟨hne, hj, hno⟩ := (TextLibs.Url.splitOn_iff d t _).1 rfl
  constructor
  · intro hx
    refine ⟨hno x hx, ?_⟩
    obtain ⟨l, m, e⟩ := List.append_of_mem hx
    rw [e] at hj
    have hb : ∃ b : T, TextLibs.Url.joinWith [d] (x :: m) = x ++ b ∧ (b = [] ∨ b.head? = some d) := by
      cases m with
      | nil => exact ⟨[], by simp [TextLibs.Url.joinWith], .inl rfl⟩
      | cons y m => exact ⟨[d] ++ TextLibs.Url.joinWith [d] (y :: m), by simp [TextLibs.Url.joinWith], .inr rfl⟩
    obtain ⟨b, hb, hb'⟩ := hb
    cases l with
    | nil => exact ⟨[], b, by rw [← hj]; simpa using hb, .inl rfl, hb'⟩
    | cons y l => refine ⟨TextLibs.Url.joinWith [d] (y :: l) ++ [d], b, ?_, .inr (by simp), hb'⟩
                  rw [← hj, joinWith_app d (by simp) (by simp), hb]; simp
  · rintro ⟨hx, a, b, rfl, ha, hb⟩
    have h1 : ∃ l : List T, (∀ y ∈ l, d ∉ y) ∧ ∀ m : List T, m ≠ [] → TextLibs.Url.joinWith [d] (l ++ m) = a ++ TextLibs.Url.joinWith [d] m := by
      rcases ha with rfl | ha
      · exact ⟨[], by simp, by simp⟩
      · obtain ⟨a', rfl⟩ := List.getLast?_eq_some_iff.1 ha
        obtain ⟨k1, k2, k3⟩ := (TextLibs.Url.splitOn_iff d a' _).1 rfl
        exact ⟨_, k3, fun m hm => by rw [joinWith_app d k1 hm, k2]⟩
    have h2 : ∃ m : List T, (∀ y ∈ m, d ∉ y) ∧ TextLibs.Url.joinWith [d] (x :: m) = x ++ b := by
      cases b with
      | nil => exact ⟨[], by simp, by simp [TextLibs.Url.joinWith]⟩
      | cons c b =>
        obtain rfl : c = d := by simpa using hb
        obtain ⟨k1, k2, k3⟩ := (TextLibs.Url.splitOn_iff c b _).1 rfl
        exact ⟨_, k3, by rw [show ∀ m : List T, x :: m = [x] ++ m from fun _ => rfl, joinWith_app c (by simp) k1, k2]; simp [TextLibs.Url.joinWith]⟩
    obtain ⟨l, h1, h1'⟩ := h1
    obtain ⟨m, h2, h2'⟩ := h2
    rw [(TextLibs.Url.splitOn_iff d _ (l ++ x :: m)).2 ⟨by simp, by rw [h1' _ (by simp), h2']; simp, by
      intro y hy; rcases List.mem_append.1 hy with h | h
      · exact h1 y h
      · rcases List.mem_cons.1 h with rfl | h
        · exact hx
        · exact h2 y h⟩]
    simp
/-- The same list by recursion over the text, which `decide` can run -/
def fields (d : Nat) : T → List T
  | [] => [[]]
  | c :: r => if c = d then [] :: fields d r else TextLibs.Url.consHead c (fields d r)
theorem fields_eq (d : Nat) (t : T) : TextLibs.Url.splitOn [d] t = fields d t := by
  induction t with
  | nil => exact TextLibs.Url.splitOn_nil _
  | cons c t ih =>
    unfold fields
    by_cases h : c = d
    · subst h; rw [TextLibs.Url.splitOn_one_hit, ih]; simp
    · rw [TextLibs.Url.splitOn_one_miss _ _ _ h, ih]; simp [h]
instance (d : Nat) (x t : T) : Decidable (Field d x t) := decidable_of_iff (x ∈ fields d t) (by rw [← fields_eq]; exact mem_split d x t)

theorem wantPort_v (s : St) (r : Req) : ∃ v, requestPort (W2 nf ip) r.v s = (.ok v, s) ∧ ((v = .none ∧ wantPort r = portText) ∨ v = .str (wantPort r)) := by
  refine ⟨_, requestPort_v nf ip s r, ?_⟩
  unfold wantPort
  by_cases h : 58 ∈ r.host <;> cases h2 : HttpMod.intOfStr (r.host.dropWhile (· ≠ 58)).tail <;> simp [h, h2]
theorem split_len (d : Nat) (t : T) : (TextLibs.Url.splitOn [d] t).length ≤ t.length + 1 := by
  induction t with
  | nil => simp [TextLibs.Url.splitOn_nil]
  | cons c t ih =>
    by_cases h : c = d
    · subst h; rw [TextLibs.Url.splitOn_one_hit]; simpa using ih
    · obtain ⟨x, l, e⟩ := List.exists_cons_of_ne_nil (TextLibs.Url.splitOn_ne_nil [d] t)
      rw [TextLibs.Url.splitOn_one_miss _ _ _ h]; rw [e] at ih ⊢; simp [TextLibs.Url.consHead] at *; omega
/-- The first port that is equal ends the loop: some port is equal. -/
def isT (w : T) (x : V) : Bool := match x with | .str b => decide (b = w) | _ => false
theorem loop_eq (w : T) (l : List V) : ∀ b : V, loopR (fun b x => if isT w x then .inr (.bool true) else .inl b) (fun b => b) l b = if l.any (isT w) then .bool true else b := by
  induction l with
  | nil => intro b; rfl
  | cons x r ih => intro b; unfold loopR; cases h : isT w x <;> simp [h, ih]
theorem any_port (t w : T) : (((TextLibs.Url.splitOn [44] t).map V.str).any (isT w)) = decide (Field 44 w t) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← mem_split, List.any_map, List.any_eq_true]
  simp [isT]
theorem returnOkPort_v (p : V) (c : Ck) (r : Req) (u : Bool) (n : Nat) (hl : (c.port.getD []).length + 1 < n) :
    Gives (dpReturnOkPort (Wpol nf ip) n (p, c.v, reqV r u)) (.bool (decide (∀ t, c.port = some t → t ≠ [] → Field 44 (wantPort r) t))) := fun s => by
  have e1 : attrI "port" c.v = pure (strO c.port) := rfl
  have e2 : (also iterT (also (polT nf ip) txt)) "request_port(_)" [reqV r u] = some (requestPort (W2 nf ip) r.v) := rfl
  obtain ⟨v, hv, hw⟩ := wantPort_v nf ip s r
  unfold dpReturnOkPort
  cases hp : c.port with
  | none => refine ⟨[], ?_⟩
            rw [hp] at e1
            simp only [vrun, ↓e1]; run [strO]; simp [truthV, sumE, pure_run]
  | some t =>
    rw [hp] at e1 hl
    by_cases ht : t = []
    · subst ht
      refine ⟨[], ?_⟩
      simp only [vrun, ↓e1]; run [strO]; simp [truthV, sumE, pure_run]
    · apply Exists.intro
      have h1 : truthV (.str t) = true := by simp [truthV, ht]
      have h3 : (if isNoneV v = true then (.ok (.str (cs "80")), s) else (.ok v, s) : Except V V × St) = (.ok (.str (wantPort r)), s) := by
        rcases hw with ⟨rfl, h⟩ | rfl
        · rw [h]; rfl
        · rfl
      simp only [vrun, ↓e1, ↓e2]
      run [strO, h1, hv, h3, show cs "," = [44] from rfl]
      rw [over_run (step := fun b x => if isT (wantPort r) x then .inr (.bool true) else .inl b) n _ _ rfl (by have := split_len 44 t; simp at hl ⊢; omega) _ _ _ (by
        intro b x hx s
        obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx
        run [isT]
        by_cases hu : q = wantPort r <;> simp [hu, pure_run])]
      rw [loop_eq, any_port]
      by_cases hu : Field 44 (wantPort r) t
      · run [hu, decide_true, ite_true, truthV]; simp [hu, sumE, pure_run]; rfl
      · run [hu, decide_false, ite_false, truthV]; simp [hu, ht, sumE, pure_run]

/-- A numeral that `int()` takes -/
def isNum (t : T) : Bool := (HttpMod.intOfStr t).isSome
/-- `w` is an item of `l` and the items up to it are numerals. -/
def Reached (w : T) (l : List T) : Prop := ∃ a b : List T, l = a ++ w :: b ∧ ∀ x ∈ a ++ [w], isNum x = true
theorem reached_cons (w x : T) (l : List T) : Reached w (x :: l) ↔ isNum x = true ∧ (x = w ∨ Reached w l) := by
  constructor
  · rintro ⟨a, b, e, h⟩
    cases a with
    | nil => simp at e; exact ⟨by rw [e.1]; exact h w (by simp), .inl e.1⟩
    | cons y a => simp at e; obtain ⟨rfl, e⟩ := e
                  exact ⟨h x (by simp), .inr ⟨a, b, e, fun z hz => h z (by simp at hz ⊢; exact .inr hz)⟩⟩
  · rintro ⟨h1, rfl | ⟨a, b, rfl, h⟩⟩
    · exact ⟨[], l, rfl, by simpa using h1⟩
    · exact ⟨x :: a, b, rfl, fun z hz => by
        rcases List.mem_cons.1 (show z ∈ x :: (a ++ [w]) from hz) with rfl | hz
        · exact h1
        · exact h z hz⟩
def portStep (w : T) (b x : V) : V ⊕ (V ⊕ V) := match x with
  | .str t => if isNum t then (if t = w then .inr (.inl (.bool true)) else .inl b) else .inr (.inr (.bool false))
  | _ => .inl b
theorem loop_ports (w : T) (l : List T) : (loopR (portStep w) .inl (l.map .str) (.bool false) = .inl (.bool true) ∧ Reached w l) ∨
    ((loopR (portStep w) .inl (l.map .str) (.bool false) = .inl (.bool false) ∨ loopR (portStep w) .inl (l.map .str) (.bool false) = .inr (.bool false)) ∧ ¬Reached w l) := by
  induction l with
  | nil => exact .inr ⟨.inl rfl, fun ⟨a, b, e, _⟩ => by simp at e⟩
  | cons x l ih =>
    rw [reached_cons]
    simp only [List.map_cons, loopR, portStep]
    by_cases h1 : isNum x = true
    · by_cases h2 : x = w
      · subst h2; simp [h1]
      · simpa [h1, h2] using ih
    · simp [h1]
theorem truth_bool (b : Bool) : truthV (.bool b) = b := rfl
/-- A cookie whose port is not specified: the port is not looked at, None too. -/
theorem setOkPort_none (p : V) (c : Ck) (r : V) (n : Nat) (hs : c.portSpec = false) : Gives (dpSetOkPort (Wpol nf ip) n (p, c.v, r)) (.bool true) := gives_pure fun s => by
  have e0 : attrI "port_specified" c.v = pure (.bool c.portSpec) := rfl
  unfold dpSetOkPort
  simp only [vrun, ↓e0]; run [hs, truthV]
theorem setOkPort_v (p : V) (c : Ck) (r : Req) (u : Bool) (n : Nat) (t : T) (ht : c.port = some t) (hl : t.length + 1 < n) :
    ∃ b, Gives (dpSetOkPort (Wpol nf ip) n (p, c.v, reqV r u)) (.bool b) ∧
      (b = true ↔ (c.portSpec = true → ∃ l, t = TextLibs.Url.joinWith [44] l ∧ (∀ x ∈ l, 44 ∉ x) ∧ Reached (wantPort r) l)) := by
  obtain ⟨hne, hj, hno⟩ := (TextLibs.Url.splitOn_iff 44 t _).1 rfl
  have hP : (∃ l, t = TextLibs.Url.joinWith [44] l ∧ (∀ x ∈ l, 44 ∉ x) ∧ Reached (wantPort r) l) ↔ Reached (wantPort r) (TextLibs.Url.splitOn [44] t) := by
    constructor
    · rintro ⟨l, e, h1, h2⟩
      have : l ≠ [] := by rintro rfl; obtain ⟨a, b, e, _⟩ := h2; simp at e
      rwa [(TextLibs.Url.splitOn_iff 44 t l).2 ⟨this, e.symm, h1⟩]
    · exact fun h => ⟨_, hj.symm, hno, h⟩
  rw [hP]
  have e1 : attrI "port" c.v = pure (.str t) := by unfold Ck.v; rw [ht]; rfl
  have e0 : attrI "port_specified" c.v = pure (.bool c.portSpec) := rfl
  have e2 : (also iterT (also (polT nf ip) txt)) "request_port(_)" [reqV r u] = some (requestPort (W2 nf ip) r.v) := rfl
  cases hs : c.portSpec with
  | false =>
    refine ⟨true, gives_pure fun s => ?_, by simp⟩
    unfold dpSetOkPort
    simp only [vrun, ↓e0]; run [hs, truthV]
  | true =>
    have key : ∀ s, ∃ c', dpSetOkPort (Wpol nf ip) n (p, c.v, reqV r u) s = ((match loopR (portStep (wantPort r)) .inl ((TextLibs.Url.splitOn [44] t).map .str) (.bool false) with
        | .inl v => .ok (.bool (truthV v)) | .inr v => .ok v), { s with cells := s.cells ++ c' }) := by
      intro s
      obtain ⟨v, hv, hw⟩ := wantPort_v nf ip s r
      rcases hw with ⟨rfl, h⟩ | rfl
      all_goals
        apply Exists.intro
        unfold dpSetOkPort
        simp only [vrun, ↓e0, ↓e1, ↓e2]
        run [hs, hv, truth_bool, isNoneV, show cs "," = [44] from rfl]
        try rw [show cs "80" = wantPort r from h.symm]
        rw [over_run (step := portStep (wantPort r)) n _ _ rfl (by have := split_len 44 t; simp; omega) _ _ _ (by
          intro b x hx s
          obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx
          unfold portStep isNum
          run [intV]
          cases hi : HttpMod.intOfStr q with
          | none => run [isExcV]; simp [sumE, pure_run, raise_run]
          | some k => by_cases hu : q = wantPort r <;> simp [hu, sumE, pure_run, bind_run])]
        cases loopR (portStep (wantPort r)) .inl ((TextLibs.Url.splitOn [44] t).map .str) (.bool false) with
        | inl v => run []; cases h : truthV v <;> simp [h, sumE, pure_run] <;> rfl
        | inr v => run []
    rcases loop_ports (wantPort r) (TextLibs.Url.splitOn [44] t) with ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩ <;> rw [h1] at key
    · exact ⟨true, key, by simp [h2]⟩
    · exact ⟨false, key, by simp [h2]⟩
    · exact ⟨false, key, by simp [h2]⟩

/-! ### Domains -/

/-- The host that is compared: with .local if it has no dot -/
def effHost (r : Req) : T := if dot ∈ hostOf r then hostOf r else hostOf r ++ cs ".local"
def dotted (t : T) : T := if t.head? = some dot then t else dot :: t
def withDot (t : T) : T := if t = [] then [] else dotted t
/-- RFC 2965 matches domains; Netscape cookies need the domain, with a dot, at the end of the host. An unspecified domain must be equal if the flag DomainStrictNonDomain is on. -/
def DomainOk (p : Pol) (c : Ck) (n : Int) (er : T) : Prop :=
  (n = 0 → p.nsDomain.testBit 1 = true → c.domainSpec = false → c.domain = er) ∧ (0 < n → Matches isIp (lower er) (lower c.domain)) ∧ (n = 0 → withDot c.domain <:+ dot :: er)
theorem and2 (n : Nat) : (n &&& 2 = 0) ↔ n.testBit 1 = false := by
  constructor
  · intro h; have := congrArg (·.testBit 1) h; simpa [Nat.testBit_and, show Nat.testBit 2 1 = true from rfl] using this
  · intro h; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i = 1
    · subst hi; simp [h]
    · have : Nat.testBit 2 i = false := by rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.testBit_two_pow]; simp; omega
      simp [this]
theorem flag_dec (n : Nat) : (((((n : Int).toNat &&& (2 : Int).toNat : Nat) : Int) != 0)) = n.testBit 1 := by
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, Int.toNat_natCast]
  have := and2 n
  cases h : n.testBit 1
  · simp [this.2 h]
  · simp only [iff_true]; intro h2
    have : n &&& 2 = 0 := Int.natCast_eq_zero.1 h2
    rw [and2, h] at this; cases this
theorem isEmpty_dec (t : T) : t.isEmpty = decide (t = []) := by cases t <;> rfl
theorem withDot_cases (t : T) : (t.isEmpty = true ∧ withDot t = t) ∨ (t.isEmpty = false ∧ decide (t.head? = some dot) = true ∧ withDot t = t) ∨ (t.isEmpty = false ∧ decide (t.head? = some dot) = false ∧ withDot t = [dot] ++ t) := by
  unfold withDot dotted
  cases t with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons c t => by_cases h : c = dot <;> simp [h]
theorem returnOkDomain_v (p : Pol) (c : Ck) (r : Req) (u : Bool) (n : Int) (hn : c.version = some n) (hr : refused nf ip r.url = none) :
    ∃ b, Gives (dpReturnOkDomain (Wpol nf ip) (p.v, c.v, reqV r u)) (.bool b) ∧ (b = true ↔ DomainOk p c n (effHost r)) := by
  have he : ∀ s : St, effRequestHost (W3 nf ip) r.v s = (.ok (.tup [.str (hostOf r), .str (effHost r)]), s) := fun s => by rw [effRequestHost_v nf ip s r, hr]; rfl
  refine ⟨!(decide (n = 0) && p.nsDomain.testBit 1 && !c.domainSpec && !decide (c.domain = effHost r)) && !(decide (0 < n) && !decide (Matches isIp (lower (effHost r)) (lower c.domain))) && !(decide (n = 0) && !(withDot c.domain).isSuffixOf (dot :: effHost r)), gives_pure fun s => ?_, ?_⟩
  · unfold dpReturnOkDomain Pol.v Ck.v reqV
    rw [hn]
    run [he, dot_cs, isPre1, domainMatch_v, truth_bool]
    rcases withDot_cases c.domain with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    all_goals simp only [g1, g2, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    all_goals run [flag_dec, truth_bool]
    all_goals try rw [g3]
    all_goals
      simp only [List.cons_append, List.nil_append]
      generalize p.nsDomain.testBit 1 = y
      generalize c.domainSpec = z
      generalize List.isSuffixOf _ (dot :: effHost r) = x
      rw [show (c.domain != effHost r) = !decide (c.domain = effHost r) by rw [Bool.eq_iff_iff]; simp, show (n == 0) = decide (n = 0) by rw [Bool.eq_iff_iff]; simp, show decide (n > 0) = decide (0 < n) from rfl]
      generalize decide (c.domain = effHost r) = q
      generalize decide (n = 0) = v
      generalize decide (0 < n) = w
      generalize decide (Matches isIp (lower (effHost r)) (lower c.domain)) = m
      cases v <;> cases w <;> cases q <;> cases m <;> cases x <;> cases y <;> cases z <;> rfl
  · unfold DomainOk
    rw [← List.isSuffixOf_iff_suffix]
    generalize (withDot c.domain).isSuffixOf (dot :: effHost r) = x
    generalize p.nsDomain.testBit 1 = y
    generalize c.domainSpec = z
    by_cases h1 : n = 0
    · subst h1; cases x <;> cases y <;> cases z <;> by_cases h : c.domain = effHost r <;> simp [h]
    · by_cases h2 : 0 < n <;> by_cases h : Matches isIp (lower (effHost r)) (lower c.domain) <;> simp [h, h1, h2]

/-- The first check of a domain before its cookies are looked at: the domain, with a dot, ends the host or the host with .local, each with a dot; and the two lists allow it. -/
def DomainReturn (p : Pol) (d : T) (h er : T) : Prop := (withDot d <:+ dotted h ∨ withDot d <:+ dotted er) ∧ (∀ b ∈ p.blocked, ¬UserMatches (lower d) (lower b)) ∧ ∀ l, p.allowed = some l → ∃ b ∈ l, UserMatches (lower d) (lower b)
theorem dotted_run {σ : Type} (t : T) (s : σ) : (if (!decide (t.head? = some dot)) = true then (.ok (.str ([dot] ++ t)), s) else (.ok (.str t), s) : Except V V × σ) = (.ok (.str (dotted t)), s) := by
  unfold dotted; by_cases h : t.head? = some dot <;> simp [h]
set_option maxHeartbeats 2000000 in
theorem domainReturnOk_v (k : Nat) (p : Pol) (d : T) (r : Req) (u : Bool) (hr : refused nf ip r.url = none) (h1 : p.blocked.length < k) (h2 : ∀ l, p.allowed = some l → l.length < k) :
    ∃ b, Gives (dpDomainReturnOk (Wpo2 nf ip k) (p.v, .str d, reqV r u)) (.bool b) ∧ (b = true ↔ DomainReturn p d (hostOf r) (effHost r)) := by
  have he : ∀ s : St, effRequestHost (W3 nf ip) r.v s = (.ok (.tup [.str (hostOf r), .str (effHost r)]), s) := fun s => by rw [effRequestHost_v nf ip s r, hr]; rfl
  have hb := isBlocked_v nf ip p d k h1
  have ha := isNotAllowed_v nf ip p d k h2
  have e5 : (also iterT (also (polFns nf ip k) (also (polT nf ip) txt))) "eff_request_host(_)" [reqV r u] = some (effRequestHost (W3 nf ip) r.v) := rfl
  have e6 : (also iterT (also (polFns nf ip k) (also (polT nf ip) txt))) "_.is_blocked(_)" [p.v, .str d] = some (dpIsBlocked (Wpol nf ip) k (p.v, .str d)) := rfl
  have e7 : (also iterT (also (polFns nf ip k) (also (polT nf ip) txt))) "_.is_not_allowed(_)" [p.v, .str d] = some (dpIsNotAllowed (Wpol nf ip) k (p.v, .str d)) := rfl
  generalize hB : decide (∃ b ∈ p.blocked, UserMatches (lower d) (lower b)) = B at hb
  generalize hA : decide (∃ l, p.allowed = some l ∧ ∀ b ∈ l, ¬UserMatches (lower d) (lower b)) = A at ha
  refine ⟨((withDot d).isSuffixOf (dotted (hostOf r)) || (withDot d).isSuffixOf (dotted (effHost r))) && !B && !A, fun s => ?_, ?_⟩
  · obtain ⟨c1, hb⟩ := hb s
    obtain ⟨c2, ha⟩ := ha { s with cells := s.cells ++ c1 }
    unfold dpDomainReturnOk
    simp only [vrun, ↓e5, ↓e6, ↓e7]
    run [he, dot_cs, isPre1, truth_bool]
    rw [dotted_run]
    run []
    rw [dotted_run]
    run []
    rcases withDot_cases d with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    all_goals simp only [g1, g2, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    all_goals run [truth_bool, hb]
    all_goals try rw [g3]
    all_goals
      generalize List.isSuffixOf _ (dotted (hostOf r)) = x
      generalize List.isSuffixOf _ (dotted (effHost r)) = y
      cases x <;> cases y <;> cases B <;> cases A <;> simp only [Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, Bool.true_or, Bool.or_true, Bool.or_false, Bool.true_and, Bool.false_and, Bool.and_false] <;> (try run2 [hb, ha, truth_bool]) <;>
        first
        | (refine ⟨[], ?_⟩; simp; done)
        | (refine ⟨c1, ?_⟩; simp; done)
        | (refine ⟨c1 ++ c2, ?_⟩; simp; done)
  · unfold DomainReturn
    rw [← List.isSuffixOf_iff_suffix, ← List.isSuffixOf_iff_suffix]
    simp only [Bool.and_eq_true, Bool.or_eq_true, ← hA, ← hB, Bool.not_eq_true', decide_eq_false_iff_not, and_assoc]
    refine and_congr Iff.rfl (and_congr ⟨fun h b hb hu => h ⟨b, hb, hu⟩, fun h ⟨b, hb, hu⟩ => h b hb hu⟩ ⟨fun h l hl => ?_, fun h ⟨l, hl, hn⟩ => ?_⟩)
    · exact Classical.byContradiction fun h2 => h ⟨l, hl, fun b hb hu => h2 ⟨b, hb, hu⟩⟩
    · obtain ⟨b, hb, hu⟩ := h l hl; exact hn b hb hu
end
end PyLean.CoreLibs.ValMod
