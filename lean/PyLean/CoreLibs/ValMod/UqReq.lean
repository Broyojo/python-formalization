import PyLean.CoreLibs.ValMod.UqProxy
import PyLean.CoreLibs.ValMod.UqAuth

/-! # Requests and authentication of `Lib/urllib/request.py` on actual headers and texts

base64, the hashes, `capitalize` and the like are any functions here, given to a statement as arguments;
what is fixed is the text that they get and what is made of their answer. -/

namespace PyLean.CoreLibs.ValMod.Uq

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

abbrev Hd := List (T × T)
/-- The two dicts of a request: `headers` and `unredirected_hdrs` -/
structure Rq where
  headers : Hd
  unred : Hd
deriving DecidableEq, Inhabited
/-- `get_header(name)` -/
def Rq.get (r : Rq) (n : T) : Option T := (dget r.headers n).or (dget r.unred n)
def Rq.has (r : Rq) (n : T) : Bool := (dget r.headers n).isSome || (dget r.unred n).isSome
/-- `add_unredirected_header(name, value)` -/
def Rq.add (cap : T → T) (r : Rq) (n v : T) : Rq := { r with unred := dset r.unred (cap n) v }

/-- The request `r` with the unredirected header `n`: `v`, and nothing else changed -/
def WithHeader (r r' : Rq) (n v : T) : Prop := r'.headers = r.headers ∧ SetAll r.unred [n] v r'.unred
theorem withHeader (cap : T → T) (r : Rq) (n v : T) : WithHeader r (r.add cap n v) (cap n) v := ⟨rfl, setAll_foldl v [cap n] r.unred⟩

/-- The value of the header for a user and a password; the bytes are UTF-8, which raises for a surrogate. -/
def Basic (utf8 : T → Except V (List Nat)) (b64 : List Nat → T) (user pw : T) (h : T) : Prop :=
  ∃ b, utf8 (user ++ 58 :: pw) = .ok b ∧ h = cs "Basic " ++ b64 b

/-! ## `retry_http_basic_auth` (`:997-1007`) -/

/-- `found` is what `find_user_password(realm, host)` gives, the user as `%s` writes it; the last part is
whether `parent.open(req, timeout=req.timeout)` is called and returned. -/
def retryBasic (cap : T → T) (utf8 : T → Except V (List Nat)) (b64 : List Nat → T) (found : T × Option T) (name : T) (r : Rq) : Except V (Rq × Bool) :=
  match found.2 with
  | some pw => do
    let raw := found.1 ++ cs ":" ++ pw
    let auth := cs "Basic " ++ b64 (← utf8 raw)
    if r.get name = some auth then return (r, false)
    return (r.add cap name auth, true)
  | none => return (r, false)

/-- **`retry_http_basic_auth(host, req, realm)`**: without a password, or if the request has the header
with this very value already, None and nothing changed; else the header is set, and the request is
opened again. -/
def RetrySpec (F : (T → T) → (T → Except V (List Nat)) → (List Nat → T) → T × Option T → T → Rq → Except V (Rq × Bool)) : Prop :=
  ∀ cap utf8 b64 user name r,
    F cap utf8 b64 (user, none) name r = .ok (r, false) ∧
    ∀ pw, (∀ e, utf8 (user ++ 58 :: pw) = .error e → F cap utf8 b64 (user, some pw) name r = .error e) ∧
      ∀ h, Basic utf8 b64 user pw h →
        (r.get name = some h → F cap utf8 b64 (user, some pw) name r = .ok (r, false)) ∧
        (r.get name ≠ some h → ∃ r', F cap utf8 b64 (user, some pw) name r = .ok (r', true) ∧ WithHeader r r' (cap name) h)

theorem retry_spec : RetrySpec retryBasic := by
  intro cap utf8 b64 user name r
  have e0 : ∀ pw : T, user ++ cs ":" ++ pw = user ++ 58 :: pw := fun pw => by simp [show cs ":" = [58] from rfl]
  refine ⟨rfl, fun pw => ⟨fun e h => ?_, ?_⟩⟩
  · simp only [retryBasic, e0, h]; rfl
  · rintro h ⟨b, h1, rfl⟩
    refine ⟨fun h2 => ?_, fun h2 => ⟨_, ?_, withHeader cap r name _⟩⟩
    · simp only [retryBasic, e0, h1, bind, Except.bind, h2, if_true]; rfl
    · simp only [retryBasic, e0, h1, bind, Except.bind, h2, if_false]; rfl

/-! ## `http_request` (`:1009-1020`) -/

/-- `isAuth` is `is_authenticated(req.full_url)`, `none` if the manager has no such method; `found` is
`find_user_password(None, req.full_url)`, both as `format` writes them; `strip` is that of a text. -/
def basicRequest (cap : T → T) (utf8 : T → Except V (List Nat)) (b64 : List Nat → T) (isAuth : Option Bool) (found : T × T) (r : Rq) : Except V Rq := do
  if (match isAuth with | none => true | some b => !b) then return r
  if !r.has (cs "Authorization") then
    let credentials ← utf8 (found.1 ++ cs ":" ++ found.2)
    let auth := b64 credentials
    return r.add cap (cs "Authorization") (cs "Basic " ++ strip auth)
  return r

/-- **`http_request(req)`** of the basic handlers: the header Authorization is put in, beside the headers
that are not redirected, exactly if the manager says that the URL is authenticated and the request has
no such header; nothing else changes. -/
def BasicRequestSpec (F : (T → T) → (T → Except V (List Nat)) → (List Nat → T) → Option Bool → T × T → Rq → Except V Rq) : Prop :=
  ∀ cap utf8 b64 isAuth user pw r, (∀ b, strip (b64 b) = b64 b) →
    ((isAuth ≠ some true ∨ (∃ v, r.get (cs "Authorization") = some v)) → F cap utf8 b64 isAuth (user, pw) r = .ok r) ∧
    (isAuth = some true → r.get (cs "Authorization") = none →
      (∀ e, utf8 (user ++ 58 :: pw) = .error e → F cap utf8 b64 isAuth (user, pw) r = .error e) ∧
      ∀ h, Basic utf8 b64 user pw h → ∃ r', F cap utf8 b64 isAuth (user, pw) r = .ok r' ∧ WithHeader r r' (cap (cs "Authorization")) h)

theorem has_get (r : Rq) (n : T) : r.has n = (r.get n).isSome := by
  unfold Rq.has Rq.get; cases dget r.headers n <;> simp

theorem basicRequest_spec : BasicRequestSpec basicRequest := by
  intro cap utf8 b64 isAuth user pw r hs
  have e0 : user ++ cs ":" ++ pw = user ++ 58 :: pw := by simp [show cs ":" = [58] from rfl]
  refine ⟨fun h => ?_, fun h1 h2 => ⟨fun e h => ?_, ?_⟩⟩
  · rcases isAuth with _ | _ | _
    · rfl
    · rfl
    · rcases h with h | ⟨v, h⟩
      · exact absurd rfl h
      · simp only [basicRequest, has_get, h]; rfl
  · subst h1; simp only [basicRequest, has_get, h2, e0, h]; rfl
  · rintro h ⟨b, h3, rfl⟩
    subst h1
    refine ⟨_, ?_, withHeader cap r _ _⟩
    simp only [basicRequest, has_get, h2, e0, h3, bind, Except.bind, hs]; rfl

/-! ## Digest: `get_algorithm_impls`, `get_cnonce`, `get_authorization` (`:1193-1207`, `:1120-1129`, `:1131-1191`) -/

/-- `hashlib.md5(b).hexdigest()` and so on, any functions of the bytes; `ascii` is `encode("ascii")`. -/
structure Hash where
  ascii : T → Except V (List Nat)
  md5 : List Nat → T
  sha1 : List Nat → T
  sha256 : List Nat → T

abbrev Fun := T → Except V T
def algorithmImpls (W : Hash) (algorithm : T) : Except V (Fun × (T → Fun)) := do
  let H : Fun ←
    if algorithm = cs "MD5" then pure (fun x => do return W.md5 (← W.ascii x))
    else if algorithm = cs "SHA" then pure (fun x => do return W.sha1 (← W.ascii x))
    else if algorithm = cs "SHA-256" then pure (fun x => do return W.sha256 (← W.ascii x))
    else throw (.exc "ValueError" [.str (cs "Unsupported digest authentication algorithm " ++ UnicodeObj.unicodeRepr algorithm)])
  let KD := fun s d => H (s ++ cs ":" ++ d)
  return (H, KD)

/-- The names of RFC 7616 and the older `SHA`, and their hashes -/
inductive Named (W : Hash) : T → (List Nat → T) → Prop
  | md5 : Named W (cs "MD5") W.md5
  | sha : Named W (cs "SHA") W.sha1
  | sha256 : Named W (cs "SHA-256") W.sha256
/-- `d` is the hexadecimal digest of the text `t`. -/
def Digest (W : Hash) (h : List Nat → T) (t : T) (d : T) : Prop := ∃ b, W.ascii t = .ok b ∧ d = h b

/-- **`get_algorithm_impls(algorithm)`** gives for one of the three names, written so, the functions
H and KD with H(x) the digest of x and KD(s, d) that of `s:d`; for another name ValueError. -/
def ImplsSpec (F : Hash → T → Except V (Fun × (T → Fun))) : Prop := ∀ W algorithm,
  (∀ h, Named W algorithm h → ∃ H KD, F W algorithm = .ok (H, KD) ∧ ∀ x,
    (∀ d, Digest W h x d → H x = .ok d) ∧ (∀ e, W.ascii x = .error e → H x = .error e) ∧
    ∀ s d r, x = s ++ 58 :: d → (Digest W h x r → KD s d = .ok r) ∧ ∀ e, W.ascii x = .error e → KD s d = .error e) ∧
  ((∀ h, ¬Named W algorithm h) → F W algorithm = .error (.exc "ValueError" [.str (cs "Unsupported digest authentication algorithm " ++ UnicodeObj.unicodeRepr algorithm)]))

theorem impls_spec : ImplsSpec algorithmImpls := by
  intro W algorithm
  refine ⟨fun h hn => ?_, fun hn => ?_⟩
  · cases hn <;> refine ⟨_, _, rfl, fun x => ⟨?_, fun e he => by simp only [he]; rfl, ?_⟩⟩
    all_goals first
      | (rintro d ⟨b, h1, rfl⟩; simp only [h1]; rfl)
      | (rintro s d r rfl
         have e0 : s ++ cs ":" ++ d = s ++ 58 :: d := by simp [show cs ":" = [58] from rfl]
         refine ⟨?_, fun e he => by simp only [e0, he]; rfl⟩
         rintro ⟨b, h1, rfl⟩; simp only [e0, h1]; rfl)
  · have h1 : algorithm ≠ cs "MD5" := fun h => hn W.md5 (h ▸ .md5)
    have h2 : algorithm ≠ cs "SHA" := fun h => hn W.sha1 (h ▸ .sha)
    have h3 : algorithm ≠ cs "SHA-256" := fun h => hn W.sha256 (h ▸ .sha256)
    simp only [algorithmImpls, h1, h2, h3, if_false]; rfl

/-- `ctime` is `time.ctime()`, `random` the eight bytes of `_randombytes(8)`. -/
def cnonce (W : Hash) (count : Nat) (nonce ctime : T) (random : List Nat) : Except V T := do
  let s := cs (toString count) ++ cs ":" ++ nonce ++ cs ":" ++ ctime ++ cs ":"
  let b := (← W.ascii s) ++ random
  let dig := W.sha1 b
  return dig.take 16
/-- **`get_cnonce(nonce)`**: the first 16 digits of the SHA-1 digest of the count of the nonce, the
nonce and the time, each with a colon after it, and then the eight random bytes. -/
def CnonceSpec (F : Hash → Nat → T → T → List Nat → Except V T) : Prop := ∀ W count nonce ctime random n, n = cs (toString count) →
    (∀ b, W.ascii (n ++ 58 :: (nonce ++ 58 :: (ctime ++ [58]))) = .ok b → ∀ a z, W.sha1 (b ++ random) = a ++ z → a.length = 16 →
      F W count nonce ctime random = .ok a) ∧
    ∀ e, W.ascii (n ++ 58 :: (nonce ++ 58 :: (ctime ++ [58]))) = .error e → F W count nonce ctime random = .error e

theorem cnonce_spec : CnonceSpec cnonce := by
  rintro W count nonce ctime random n rfl
  have e0 : cs (toString count) ++ cs ":" ++ nonce ++ cs ":" ++ ctime ++ cs ":" = cs (toString count) ++ 58 :: (nonce ++ 58 :: (ctime ++ [58])) := by
    simp [show cs ":" = [58] from rfl]
  refine ⟨fun b hb a z h1 h2 => ?_, fun e he => ?_⟩
  · simp only [cnonce, e0, hb, bind, Except.bind, h1]
    exact congrArg Except.ok (by rw [← h2, List.take_left])
  · simp only [cnonce, e0, he]; rfl

/-! ### The header -/

/-- What `get_authorization` reads: the challenge, the user and the password (None for a user that is not
known), the method and the selector of the request. -/
structure Ask where
  chal : Hd
  user : Option T
  pw : T
  method : T
  selector : T

/-- `'%08x' % n` for a natural number -/
def hex8 (n : Nat) : T := let d := (Nat.toDigits 16 n).map Char.toNat; List.replicate (8 - d.length) 48 ++ d

/-- `st` is `(nonce_count, last_nonce)`; `cn` is `get_cnonce(nonce)`, which reads the count;
`get_entity_digest` gives None (`:1209-1211`). -/
def getAuthorization (W : Hash) (cn : Nat → T → Except V T) (a : Ask) (st : Nat × Option T) : (Nat × Option T) × Except V (Option T) :=
  match dget a.chal (cs "realm"), dget a.chal (cs "nonce") with
  | some realm, some nonce =>
    let qop := dget a.chal (cs "qop")
    let algorithm := (dget a.chal (cs "algorithm")).getD (cs "MD5")
    let opaque' := dget a.chal (cs "opaque")
    match algorithmImpls W algorithm with
    | .error e => (st, .error e)
    | .ok (H, KD) =>
      match a.user with
      | none => (st, .ok none)
      | some user =>
        let A1 := user ++ cs ":" ++ realm ++ cs ":" ++ a.pw
        let A2 := a.method ++ cs ":" ++ a.selector
        let base (respdig : T) : T :=
          cs "username=\"" ++ user ++ cs "\", realm=\"" ++ realm ++ cs "\", nonce=\"" ++ nonce ++ cs "\", uri=\"" ++ a.selector ++
            cs "\", response=\"" ++ respdig ++ cs "\"" ++
          (match opaque' with | some (c :: o) => cs ", opaque=\"" ++ (c :: o) ++ cs "\"" | _ => []) ++
          cs ", algorithm=\"" ++ algorithm ++ cs "\""
        match qop with
        | none => (st, do
            let h1 ← H A1
            let h2 ← H A2
            return some (base (← KD h1 (nonce ++ cs ":" ++ h2))))
        | some qop =>
          if cs "auth" ∈ TextLibs.Url.splitOn [44] qop then
            let st := if some nonce = st.2 then (st.1 + 1, st.2) else (1, some nonce)
            (st, do
              let ncvalue := hex8 st.1
              let cnonce ← cn st.1 nonce
              let h2 ← H A2
              let noncebit := nonce ++ cs ":" ++ ncvalue ++ cs ":" ++ cnonce ++ cs ":" ++ cs "auth" ++ cs ":" ++ h2
              let h1 ← H A1
              let respdig ← KD h1 noncebit
              return some (base respdig ++ cs ", qop=auth, nc=" ++ ncvalue ++ cs ", cnonce=\"" ++ cnonce ++ cs "\""))
          else (st, .error (.exc "URLError" [.str (cs "qop '" ++ qop ++ cs "' is not supported.")]))
  | _, _ => (st, .ok none)

/-- The parts of a text with colons between them -/
def colons : List T → T
  | [] => []
  | [t] => t
  | t :: u :: l => t ++ 58 :: colons (u :: l)
/-- A field of the header: `name="value"`, or without the quotation marks -/
inductive Fd | quoted (name : String) (v : T) | plain (name : String) (v : T)
def Fd.text : Fd → T
  | .quoted n v => cs n ++ 61 :: 34 :: v ++ [34]
  | .plain n v => cs n ++ 61 :: v
/-- The fields with `, ` between them -/
def fieldsText : List Fd → T
  | [] => []
  | [f] => f.text
  | f :: g :: l => f.text ++ 44 :: 32 :: fieldsText (g :: l)

/-- **`get_authorization(req, chal)`**, after RFC 7616 (3.4.1 to 3.4.3), for a challenge with a realm, a
nonce and a known algorithm and for a known user: HA1 is the digest of `user:realm:password`, HA2 that of
`method:uri` with the selector for the uri. Without a qop the response is the digest of `HA1:nonce:HA2`,
and the count stays. With `auth` between the commas of the qop it is that of
`HA1:nonce:nc:cnonce:auth:HA2`, where nc is the count in eight hexadecimal digits: one more than before if
the nonce is the last one, else 1. The header has the fields in the order written here. Another qop is a
URLError; a challenge without a realm or a nonce, or a user that is not known, gives None. -/
def AuthorizationSpec (F : Hash → (Nat → T → Except V T) → Ask → Nat × Option T → (Nat × Option T) × Except V (Option T)) : Prop :=
  ∀ W cn a st,
    ((dget a.chal (cs "realm") = none ∨ dget a.chal (cs "nonce") = none) → F W cn a st = (st, .ok none)) ∧
    ∀ realm nonce alg, dget a.chal (cs "realm") = some realm → dget a.chal (cs "nonce") = some nonce →
      (dget a.chal (cs "algorithm") = some alg ∨ dget a.chal (cs "algorithm") = none ∧ alg = cs "MD5") →
      ((∀ h, ¬Named W alg h) → F W cn a st =
        (st, .error (.exc "ValueError" [.str (cs "Unsupported digest authentication algorithm " ++ UnicodeObj.unicodeRepr alg)]))) ∧
      ∀ h, Named W alg h →
        (a.user = none → F W cn a st = (st, .ok none)) ∧
        ∀ user, a.user = some user →
          let opq := match dget a.chal (cs "opaque") with | some o => if o = [] then [] else [Fd.quoted "opaque" o] | none => []
          let common (resp : T) := [Fd.quoted "username" user, .quoted "realm" realm, .quoted "nonce" nonce, .quoted "uri" a.selector,
            .quoted "response" resp] ++ opq ++ [.quoted "algorithm" alg]
          (∀ qop, dget a.chal (cs "qop") = some qop → ¬Field 44 (cs "auth") qop →
            F W cn a st = (st, .error (.exc "URLError" [.str (cs "qop '" ++ qop ++ cs "' is not supported.")]))) ∧
          ∀ ha1 ha2 resp, Digest W h (colons [user, realm, a.pw]) ha1 → Digest W h (colons [a.method, a.selector]) ha2 →
            (dget a.chal (cs "qop") = none → Digest W h (colons [ha1, nonce, ha2]) resp →
              F W cn a st = (st, .ok (some (fieldsText (common resp))))) ∧
            ∀ qop n c, dget a.chal (cs "qop") = some qop → Field 44 (cs "auth") qop →
              (st.2 = some nonce ∧ n = st.1 + 1 ∨ st.2 ≠ some nonce ∧ n = 1) → cn n nonce = .ok c →
              Digest W h (colons [ha1, nonce, hex8 n, c, cs "auth", ha2]) resp →
              F W cn a st = ((n, some nonce), .ok (some (fieldsText (common resp ++ [.plain "qop" (cs "auth"), .plain "nc" (hex8 n), .quoted "cnonce" c]))))

theorem cs_app (a b : String) : cs (a ++ b) = cs a ++ cs b := by simp [cs]

theorem impls_of {W : Hash} {alg : T} {h : List Nat → T} (hn : Named W alg h) :
    algorithmImpls W alg = .ok (fun x => do return h (← W.ascii x), fun s d => do return h (← W.ascii (s ++ cs ":" ++ d))) := by
  cases hn <;> rfl
theorem dig_run {W : Hash} {h : List Nat → T} {t d : T} (hd : Digest W h t d) : (do return h (← W.ascii t) : Except V T) = .ok d := by
  obtain ⟨b, h1, rfl⟩ := hd; rw [h1]; rfl

theorem authorization_spec : AuthorizationSpec getAuthorization := by
  intro W cn a st
  refine ⟨fun h => ?_, fun realm nonce alg h1 h2 h3 => ?_⟩
  · unfold getAuthorization
    rcases h with h | h
    · rw [h]
    · rw [h]; cases dget a.chal (cs "realm") <;> rfl
  have h3 : (dget a.chal (cs "algorithm")).getD (cs "MD5") = alg := by rcases h3 with h | ⟨h, rfl⟩ <;> rw [h] <;> rfl
  refine ⟨fun hn => ?_, fun h hn => ⟨fun hu => ?_, fun user hu => ?_⟩⟩
  · unfold getAuthorization; simp only [h1, h2, h3, (impls_spec W alg).2 hn]
  · unfold getAuthorization; simp only [h1, h2, h3, impls_of hn, hu]
  dsimp only
  have c1 : ∀ s d : T, s ++ cs ":" ++ d = s ++ 58 :: d := fun s d => by simp [show cs ":" = [58] from rfl]
  refine ⟨fun qop hq hf => ?_, fun ha1 ha2 resp d1 d2 => ⟨fun hq d3 => ?_, fun qop n c hq hf hc hcn d3 => ?_⟩⟩
  · have hf : ¬cs "auth" ∈ TextLibs.Url.splitOn [44] qop := fun h => hf ((mem_split 44 _ _).1 h)
    unfold getAuthorization; simp only [h1, h2, h3, impls_of hn, hu, hq, hf, if_false]
  · unfold getAuthorization
    simp only [h1, h2, h3, impls_of hn, hu, hq]
    have e1 : user ++ cs ":" ++ realm ++ cs ":" ++ a.pw = colons [user, realm, a.pw] := by simp [colons, show cs ":" = [58] from rfl]
    have e2 : a.method ++ cs ":" ++ a.selector = colons [a.method, a.selector] := by simp [colons, show cs ":" = [58] from rfl]
    have e3 : ha1 ++ cs ":" ++ (nonce ++ cs ":" ++ ha2) = colons [ha1, nonce, ha2] := by simp [colons, show cs ":" = [58] from rfl]
    obtain ⟨b1, hb1, rfl⟩ := d1; obtain ⟨b2, hb2, rfl⟩ := d2; obtain ⟨b3, hb3, rfl⟩ := d3
    simp only [e1, e2, hb1, hb2, bind, Except.bind, pure, Except.pure, e3, hb3]
    refine congrArg (fun t => (st, Except.ok (some t))) ?_
    cases dget a.chal (cs "opaque") with
    | none => simp [fieldsText, Fd.text, cs]
    | some o => cases o <;> simp [fieldsText, Fd.text, cs]
  · have hf : cs "auth" ∈ TextLibs.Url.splitOn [44] qop := (mem_split 44 _ _).2 hf
    have hs : (if some nonce = st.2 then (st.1 + 1, st.2) else (1, some nonce)) = (n, some nonce) := by
      rcases hc with ⟨h4, rfl⟩ | ⟨h4, rfl⟩
      · rw [if_pos h4.symm, h4]
      · rw [if_neg fun h => h4 h.symm]
    unfold getAuthorization
    simp only [h1, h2, h3, impls_of hn, hu, hq, hf, if_true, hs, hcn]
    have e1 : user ++ cs ":" ++ realm ++ cs ":" ++ a.pw = colons [user, realm, a.pw] := by simp [colons, show cs ":" = [58] from rfl]
    have e2 : a.method ++ cs ":" ++ a.selector = colons [a.method, a.selector] := by simp [colons, show cs ":" = [58] from rfl]
    have e3 : ha1 ++ cs ":" ++ (nonce ++ cs ":" ++ hex8 n ++ cs ":" ++ c ++ cs ":" ++ cs "auth" ++ cs ":" ++ ha2) = colons [ha1, nonce, hex8 n, c, cs "auth", ha2] := by
      simp [colons, show cs ":" = [58] from rfl]
    obtain ⟨b1, hb1, rfl⟩ := d1; obtain ⟨b2, hb2, rfl⟩ := d2; obtain ⟨b3, hb3, rfl⟩ := d3
    simp only [e1, e2, hb1, hb2, bind, Except.bind, pure, Except.pure, e3, hb3]
    refine congrArg (fun t => ((n, some nonce), Except.ok (some t))) ?_
    cases dget a.chal (cs "opaque") with
    | none => simp [fieldsText, Fd.text, cs]
    | some o => cases o <;> simp [fieldsText, Fd.text, cs]

end PyLean.CoreLibs.ValMod.Uq
