import PyLean.CoreLibs.ValMod.UqReq

/-! # Wrong bodies for `UqReq.lean`, each refuted on actual texts; the closed statements

Here the bytes are the characters, base64 and the digests give a letter and their text back, so that
another text under the digest is another answer. -/

namespace PyLean.CoreLibs.ValMod.Uq.Wrong

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.CoreLibs.ValMod.Uq

def b0 (b : List Nat) : T := 98 :: b
def rq0 : Rq := ⟨[], []⟩
def rqOf (r : Except V (Rq × Bool)) : Option (Rq × Bool) := r.toOption

/-! `retry_http_basic_auth` -/
abbrev ReF := (T → T) → (T → Except V (List Nat)) → (List Nat → T) → T × Option T → T → Rq → Except V (Rq × Bool)
/-- The header with the other dict, which a redirection keeps: the password goes along. -/
def reHeaders : ReF := fun cap u b f n r => (retryBasic cap u b f n r).map fun p => (if p.2 then ⟨p.1.unred.foldl (fun d q => dset d q.1 q.2) p.1.headers, r.unred⟩ else p.1, p.2)
/-- No test for the old header: it asks again without end. -/
def reLoop : ReF := fun cap u b f n r => match f.2 with
  | some pw => do return (r.add cap n (cs "Basic " ++ b (← u (f.1 ++ cs ":" ++ pw))), true)
  | none => .ok (r, false)
/-- The password without the user. -/
def rePw : ReF := fun cap u b f n r => retryBasic cap u b ([], f.2) n r
/-- An empty password counts as none. -/
def reEmpty : ReF := fun cap u b f n r => if f.2 = some [] then .ok (r, false) else retryBasic cap u b f n r
theorem re_new (F : ReF) (user pw : T) (h : rqOf (F id .ok b0 (user, some pw) (cs "A") rq0) ≠ some (⟨[], [(cs "A", cs "Basic " ++ b0 (user ++ 58 :: pw))]⟩, true)) : ¬RetrySpec F := fun hF => by
  obtain ⟨r', h1, h2, h3, new, h4, h5, _⟩ := (((hF id .ok b0 user (cs "A") rq0).2 pw).2 _ ⟨_, rfl, rfl⟩).2 (by simp [Rq.get, rq0, dget])
  rw [h1] at h
  obtain ⟨hd, un⟩ := r'
  dsimp only at h2 h3 h4
  subst h2
  apply h
  have h6 := h3 (cs "A")
  cases un with
  | nil => simp [dget] at h6
  | cons p un =>
    have hl : (p :: un).length ≤ 1 := by have := h5.length_le; have h7 := congrArg List.length h4; simp only [rq0, List.map_nil, List.nil_append, List.length_map] at h7; rw [h7]; simpa using this
    cases un with
    | cons _ _ => simp at hl
    | nil =>
      obtain ⟨k, v⟩ := p
      have hk : k = cs "A" := by
        by_cases e : k = cs "A"
        · exact e
        · simp [dget, e] at h6
      subst hk; simp [dget] at h6; subst h6; rfl
theorem not_reHeaders : ¬RetrySpec reHeaders := re_new _ [117] [112] (by decide +kernel)
theorem not_rePw : ¬RetrySpec rePw := re_new _ [117] [112] (by decide +kernel)
theorem not_reEmpty : ¬RetrySpec reEmpty := re_new _ [117] [] (by decide +kernel)
theorem not_reLoop : ¬RetrySpec reLoop := fun hF => by
  have := (((hF id .ok b0 [117] (cs "A") ⟨[], [(cs "A", cs "Basic bu:p")]⟩).2 [112]).2 _ ⟨_, rfl, rfl⟩).1 (by decide +kernel)
  exact absurd (congrArg rqOf this) (by decide +kernel)

/-! `http_request` -/
abbrev BaF := (T → T) → (T → Except V (List Nat)) → (List Nat → T) → Option Bool → T × T → Rq → Except V Rq
/-- Also without a word of the manager. -/
def baAlways : BaF := fun cap u b _ f r => basicRequest cap u b (some true) f r
/-- An own header is replaced. -/
def baReplace : BaF := fun cap u b i f r => if i = some true then (do return r.add cap (cs "Authorization") (cs "Basic " ++ b (← u (f.1 ++ cs ":" ++ f.2)))) else .ok r
/-- Only the redirected headers are looked at. -/
def baHeaders : BaF := fun cap u b i f r => if (dget r.headers (cs "Authorization")).isSome then .ok r else baReplace cap u b i f r
def rOf (r : Except V Rq) : Option Rq := r.toOption
def one (_ : List Nat) : T := [98]
theorem one_strip (b : List Nat) : strip (one b) = one b := by show strip [98] = [98]; decide +kernel
theorem ba_old (F : BaF) (i : Option Bool) (r : Rq) (hs : i ≠ some true ∨ ∃ v, r.get (cs "Authorization") = some v)
    (h : rOf (F id .ok one i ([117], [112]) r) ≠ some r) : ¬BasicRequestSpec F := fun hF =>
  h (congrArg rOf ((hF id .ok one i [117] [112] r one_strip).1 hs))
theorem not_baAlways : ¬BasicRequestSpec baAlways := ba_old _ none rq0 (.inl (by decide)) (by decide +kernel)
theorem not_baReplace : ¬BasicRequestSpec baReplace := ba_old _ (some true) ⟨[(cs "Authorization", [])], []⟩ (.inr ⟨[], by decide +kernel⟩) (by decide +kernel)
theorem not_baHeaders : ¬BasicRequestSpec baHeaders := ba_old _ (some true) ⟨[], [(cs "Authorization", [])]⟩ (.inr ⟨[], by decide +kernel⟩) (by decide +kernel)

/-! `get_algorithm_impls`: the functions are compared by what they give -/
def W0 : Hash := ⟨.ok, fun b => 109 :: b, fun b => 115 :: b, fun b => 50 :: b⟩
abbrev ImF := Hash → T → Except V (Fun × (T → Fun))
def Hx (r : Except V (Fun × (T → Fun))) (x : T) : Option T := match r with | .ok p => (p.1 x).toOption | _ => none
def KDx (r : Except V (Fun × (T → Fun))) (s d : T) : Option T := match r with | .ok p => (p.2 s d).toOption | _ => none
theorem im_no (F : ImF) (alg : T) (h : List Nat → T) (hn : Named W0 alg h) (s d : T)
    (hd : Hx (F W0 alg) s ≠ some (h s) ∨ KDx (F W0 alg) s d ≠ some (h (s ++ 58 :: d))) : ¬ImplsSpec F := fun hF => by
  obtain ⟨H, KD, h1, h2⟩ := (hF W0 alg).1 h hn
  rw [h1] at hd
  rcases hd with hd | hd
  · exact hd (by simp only [Hx, (h2 s).1 _ ⟨_, rfl, rfl⟩]; rfl)
  · exact hd (by simp only [KDx, ((h2 (s ++ 58 :: d)).2.2 s d _ rfl).1 ⟨_, rfl, rfl⟩]; rfl)
/-- `SHA` is taken for SHA-256. -/
def imSha : ImF := fun W a => algorithmImpls W (if a = cs "SHA" then cs "SHA-256" else a)
/-- KD without the colon. -/
def imColon : ImF := fun W a => (algorithmImpls W a).map fun p => (p.1, fun s d => p.1 (s ++ d))
/-- The two texts in the other order. -/
def imOrder : ImF := fun W a => (algorithmImpls W a).map fun p => (p.1, fun s d => p.2 d s)
/-- MD5 for a name that is not known. -/
def imElse : ImF := fun W a => match algorithmImpls W a with | .error _ => algorithmImpls W (cs "MD5") | r => r
theorem not_imSha : ¬ImplsSpec imSha := im_no _ _ _ .sha [1] [2] (by decide +kernel)
theorem not_imColon : ¬ImplsSpec imColon := im_no _ _ _ .md5 [1] [2] (by decide +kernel)
theorem not_imOrder : ¬ImplsSpec imOrder := im_no _ _ _ .md5 [1] [2] (by decide +kernel)
theorem not_imElse : ¬ImplsSpec imElse := fun hF => by
  have := (hF W0 (cs "x")).2 (by rintro h hn; generalize hx : cs "x" = x at hn; cases hn <;> exact absurd hx (by decide))
  have h2 := congrArg (fun r => Hx r []) this
  exact absurd h2 (by decide +kernel)

/-! `get_cnonce` -/
abbrev CnF := Hash → Nat → T → T → List Nat → Except V T
def cnDigits : CnF := fun W n a b r => (cnonce W n a b r).map (·.take 8)
/-- The random bytes left out. -/
def cnRandom : CnF := fun W n a b _ => cnonce W n a b []
/-- The count left out. -/
def cnCount : CnF := fun W _ a b r => cnonce W 0 a b r
def cn0 (r : Except V T) : Option T := r.toOption
theorem cn_no (F : CnF) (h : cn0 (F W0 1 [97, 97, 97] [98, 98, 98] [1, 2, 3, 4, 5, 6, 7, 8]) ≠
    some ((115 :: ([49, 58, 97, 97, 97, 58, 98, 98, 98, 58] ++ [1, 2, 3, 4, 5, 6, 7, 8])).take 16)) : ¬CnonceSpec F := fun hF =>
  h (congrArg cn0 ((hF W0 1 [97, 97, 97] [98, 98, 98] [1, 2, 3, 4, 5, 6, 7, 8] [49] (by decide +kernel)).1 _ rfl _ (([4, 5, 6, 7, 8, 9].drop 3).take 0 ++ [6, 7, 8])
    (by decide) (by decide)))
theorem not_cnDigits : ¬CnonceSpec cnDigits := cn_no _ (by decide +kernel)
theorem not_cnRandom : ¬CnonceSpec cnRandom := cn_no _ (by decide +kernel)
theorem not_cnCount : ¬CnonceSpec cnCount := cn_no _ (by decide +kernel)

/-! `get_authorization` -/
abbrev AuF := Hash → (Nat → T → Except V T) → Ask → Nat × Option T → (Nat × Option T) × Except V (Option T)
def askQ (qop : List (T × T)) : Ask := ⟨[(cs "realm", [114]), (cs "nonce", [110])] ++ qop, some [117], [112], cs "GET", [47]⟩
def auO (r : (Nat × Option T) × Except V (Option T)) : (Nat × Option T) × Option (Option T) := (r.1, r.2.toOption)
/-- The count goes on with a new nonce. -/
def auCount : AuF := fun W cn a st => getAuthorization W cn a (st.1, if st.2 = none then none else dget a.chal (cs "nonce"))
/-- `'auth' in qop`: true for `auth-int` too. -/
def auIn : AuF := fun W cn a st => getAuthorization W cn { a with chal := a.chal.map fun p => if p.1 = cs "qop" then (p.1, if (cs "auth").isPrefixOf p.2 then cs "auth" else p.2) else p } st
/-- The password and the realm change places. -/
def auRealm : AuF := fun W cn a st => match dget a.chal (cs "realm") with
  | some r => getAuthorization W cn { a with user := a.user.map fun u => u ++ 58 :: a.pw, pw := r } st
  | none => (st, .ok none)
/-- With a qop too the response of RFC 2069. -/
def auOld : AuF := fun W cn a st => (st, (getAuthorization W cn { a with chal := a.chal.filter fun p => p.1 ≠ cs "qop" } st).2)
def cnx (_ : Nat) (_ : T) : Except V T := .ok [99]
theorem au_no (F : AuF) (st : Nat × Option T) (n : Nat) (hc : st.2 = some [110] ∧ n = st.1 + 1 ∨ st.2 ≠ some [110] ∧ n = 1)
    (h : (F W0 cnx (askQ [(cs "qop", cs "auth")]) st).1 ≠ (n, some [110])) : ¬AuthorizationSpec F := fun hF => by
  have := ((((hF W0 cnx (askQ [(cs "qop", cs "auth")]) st).2 [114] [110] (cs "MD5") (by decide +kernel) (by decide +kernel) (.inr ⟨by decide +kernel, rfl⟩)).2 _ .md5).2 [117] rfl).2
    _ _ (109 :: colons [109 :: colons [[117], [114], [112]], [110], hex8 n, [99], cs "auth", 109 :: colons [cs "GET", [47]]]) ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
  have := this.2 (cs "auth") n [99] (by decide +kernel) ((mem_split 44 _ _).1 (by decide +kernel)) hc rfl ⟨_, rfl, rfl⟩
  exact h (congrArg Prod.fst this)
theorem not_auCount : ¬AuthorizationSpec auCount := au_no _ (3, some [1]) 1 (.inr ⟨by decide, rfl⟩) (by decide +kernel)
theorem not_auOld : ¬AuthorizationSpec auOld := au_no _ (0, none) 1 (.inr ⟨by decide, rfl⟩) (by decide +kernel)
theorem not_auIn : ¬AuthorizationSpec auIn := fun hF => by
  have := (((hF W0 cnx (askQ [(cs "qop", cs "auth-int")]) (0, none)).2 [114] [110] (cs "MD5") (by decide +kernel) (by decide +kernel) (.inr ⟨by decide +kernel, rfl⟩)).2 _ .md5).2 [117] rfl
  have := this.1 (cs "auth-int") (by decide +kernel) (fun h => absurd ((mem_split 44 _ _).2 h) (by decide +kernel))
  exact absurd (congrArg (fun r => (auO r).1) this) (by decide +kernel)
theorem not_auRealm : ¬AuthorizationSpec auRealm := fun hF => by
  have := ((((hF W0 cnx (askQ []) (0, none)).2 [114] [110] (cs "MD5") (by decide +kernel) (by decide +kernel) (.inr ⟨by decide +kernel, rfl⟩)).2 _ .md5).2 [117] rfl).2
    _ _ (109 :: colons [109 :: colons [[117], [114], [112]], [110], 109 :: colons [cs "GET", [47]]]) ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
  have := this.1 (by decide +kernel) ⟨_, rfl, rfl⟩
  exact absurd (congrArg auO this) (by decide +kernel)

end PyLean.CoreLibs.ValMod.Uq.Wrong

namespace PyLean.CoreLibs.ValMod.Uq

def BasicValues : Prop := RetrySpec retryBasic ∧ BasicRequestSpec basicRequest
theorem basicValues : BasicValues := ⟨retry_spec, basicRequest_spec⟩
def DigestValues : Prop := ImplsSpec algorithmImpls ∧ CnonceSpec cnonce ∧ AuthorizationSpec getAuthorization
theorem digestValues : DigestValues := ⟨impls_spec, cnonce_spec, authorization_spec⟩

end PyLean.CoreLibs.ValMod.Uq
