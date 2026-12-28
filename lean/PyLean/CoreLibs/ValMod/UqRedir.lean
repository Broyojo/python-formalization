import PyLean.CoreLibs.ValMod.UqOpen3

/-! # `http_error_302` and `_parse_realm` of `Lib/urllib/request.py` on actual headers -/

namespace PyLean.CoreLibs.ValMod.Uq

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.TextLibs.Url (quoteSpec)

/-! ## `http_error_302` (`:662-720`) -/

/-- The functions of urllib.parse, with the exceptions that they may raise; `lw` is `str.lower`. -/
structure Up where
  urlparse : T → Except V (T × T × T × T × T × T)
  urlunparse : T × T × T × T × T × T → T
  urljoin : T → T → Except V T
  lw : T → T
/-- `redirects` is `redirect_dict`, if the request has it. -/
structure Rr where
  fullUrl : T
  method : T
  headers : Hd
  redirects : Option (List (T × Nat))
/-- What comes of a redirection: None, HTTPError with a URL and a message (the code, headers and file are
the arguments), or, after the response is read and closed, `parent.open` of the new request; `d` is the
one `redirect_dict` of the old and of the new request. -/
inductive Rd | nothing | httpError (url msg : T) | opens (url method : T) (headers : Hd) (d : List (T × Nat))
deriving DecidableEq
def infMsg : T := cs "The HTTP server returned a redirect error that would lead to an infinite loop.\nThe last 30x error message was:\n"
def punctuation : T := cs "!\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~"
/-- `newurl.encode("iso-8859-1")` -/
def latin1 (t : T) : Except V (List Nat) := if t.all (· < 256) then .ok t else
  let a := (t.takeWhile (· < 256)).length
  .error (.exc "UnicodeEncodeError" [.str (cs "latin-1"), .str t, .int a, .int (a + ((t.drop a).takeWhile (256 ≤ ·)).length : Nat), .str (cs "ordinal not in range(256)")])

def http302 (P : Up) (r : Rr) (code : Int) (msg : T) (location uri : Option T) : Except V Rd :=
  match (if location.isSome then location else uri) with
  | none => .ok .nothing
  | some newurl => do
    let (scheme, netloc, path, params, query, fragment) ← P.urlparse newurl
    if scheme ∉ [cs "http", cs "https", cs "ftp", []] then
      return .httpError newurl (msg ++ cs " - Redirection to url '" ++ newurl ++ cs "' is not allowed")
    let path := if path = [] ∧ netloc ≠ [] then cs "/" else path
    let newurl := P.urlunparse (scheme, netloc, path, params, query, fragment)
    let newurl := (← latin1 newurl).flatMap (quoteSpec punctuation)
    let newurl ← P.urljoin r.fullUrl newurl
    match redirect P.lw code r.method r.headers newurl with
    | none => return .httpError r.fullUrl msg
    | some (url, m, h) =>
      match r.redirects with
      | some visited =>
        if (dget visited newurl).getD 0 ≥ 4 ∨ visited.length ≥ 10 then return .httpError r.fullUrl (infMsg ++ msg)
        else return .opens url m h (dset visited newurl ((dget visited newurl).getD 0 + 1))
      | none => return .opens url m h (dset [] newurl ((dget ([] : List (T × Nat)) newurl).getD 0 + 1))

/-- A character of a header as it is sent: the signs from `!` to `~` stay, every other byte is `%XX`. -/
def sent (c : Nat) : T := if 33 ≤ c ∧ c ≤ 126 then [c] else [37, TextLibs.Url.hexUpper.getD (c / 16) 0, TextLibs.Url.hexUpper.getD (c % 16) 0]
/-- `U` is where the header value `v` leads: the parts of `v`, with the path `/` for a host without one,
put together again, `sent` for each character, and joined to the URL of the request. -/
def Leads (P : Up) (r : Rr) (v : T) (U : Except V T) : Prop := ∃ s n p a q f, P.urlparse v = .ok (s, n, p, a, q, f) ∧
  ∀ p', ((n ≠ [] ∧ p = []) → p' = [47]) → ((n = [] ∨ p ≠ []) → p' = p) →
    ((∀ c ∈ P.urlunparse (s, n, p', a, q, f), c < 256) → U = P.urljoin r.fullUrl ((P.urlunparse (s, n, p', a, q, f)).flatMap sent)) ∧
    ((∃ c ∈ P.urlunparse (s, n, p', a, q, f), 256 ≤ c) → ∃ l, U = .error (.exc "UnicodeEncodeError" l))
/-- **`http_error_302`**: None without a Location or a URI header; Location goes before URI. HTTPError,
which names the new URL, for another scheme than http, https, ftp or none; and for a redirection that
`redirect_request` refuses. Else the new request to `U` is opened, unless a request of this chain was sent
to `U` four times before, or to ten different URLs; the visit of `U` is counted. -/
def Http302Spec (F : Up → Rr → Int → T → Option T → Option T → Except V Rd) : Prop := ∀ P r code msg location uri,
  (location = none → uri = none → F P r code msg location uri = .ok .nothing) ∧
  ∀ v, (location = some v ∨ (location = none ∧ uri = some v)) →
    (∀ e, P.urlparse v = .error e → F P r code msg location uri = .error e) ∧
    ∀ s rest, P.urlparse v = .ok (s, rest) →
      (s ≠ cs "http" ∧ s ≠ cs "https" ∧ s ≠ cs "ftp" ∧ s ≠ [] → F P r code msg location uri = .ok (.httpError v (msg ++ cs " - Redirection to url '" ++ v ++ cs "' is not allowed"))) ∧
      ((s = cs "http" ∨ s = cs "https" ∨ s = cs "ftp" ∨ s = []) → ∃ U, Leads P r v U ∧
        (∀ e, U = .error e → F P r code msg location uri = .error e) ∧
        ∀ u, U = .ok u →
          (redirect P.lw code r.method r.headers u = none → F P r code msg location uri = .ok (.httpError r.fullUrl msg)) ∧
          ∀ url m h, redirect P.lw code r.method r.headers u = some (url, m, h) →
            let d := r.redirects.getD []
            (((∃ n, dget d u = some n ∧ 4 ≤ n) ∨ 10 ≤ d.length) → F P r code msg location uri = .ok (.httpError r.fullUrl (infMsg ++ msg))) ∧
            ((∀ n, dget d u = some n → n < 4) → d.length < 10 → ∃ d', F P r code msg location uri = .ok (.opens url m h d') ∧
              dget d' u = some ((dget d u).getD 0 + 1) ∧ ∀ x, x ≠ u → dget d' x = dget d x))

theorem sent_is : ∀ c, quoteSpec punctuation c = sent c := by
  have h1 : ∀ c, c ∈ TextLibs.Url.alwaysSafeSet ∨ c ∈ punctuation → c < 127 := by
    rintro c (h | h)
    · exact (by decide +kernel : ∀ c ∈ TextLibs.Url.alwaysSafeSet, c < 127) c h
    · exact (by decide +kernel : ∀ c ∈ punctuation, c < 127) c h
  have h2 : ∀ c < 127, (c ∈ TextLibs.Url.alwaysSafeSet ∨ c ∈ punctuation) ↔ 33 ≤ c := by decide +kernel
  intro c; unfold quoteSpec sent
  by_cases h : 33 ≤ c ∧ c ≤ 126
  · rw [if_pos h, if_pos ((h2 c (by omega)).2 h.1)]
  · rw [if_neg h, if_neg (fun h3 => h ⟨(h2 c (h1 c h3)).1 h3, by have := h1 c h3; omega⟩)]

theorem http302_spec : Http302Spec http302 := by
  intro P r code msg location uri
  refine ⟨fun h1 h2 => by subst h1 h2; rfl, fun v hv => ?_⟩
  have h0 : (if location.isSome then location else uri) = some v := by rcases hv with rfl | ⟨rfl, rfl⟩ <;> rfl
  unfold http302
  simp only [h0]
  refine ⟨fun e h => by rw [h]; rfl, ?_⟩
  rintro s ⟨n, p, a, q, f⟩ h
  rw [h]
  simp only [bind, Except.bind]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [if_pos (by simp [h1, h2, h3, h4])]; rfl
  · intro h1
    rw [if_neg (fun h9 => h9 (by simpa using h1))]
    simp only [pure, Except.pure]
    generalize hw : P.urlunparse (s, n, if p = [] ∧ n ≠ [] then cs "/" else p, a, q, f) = w
    have hp : ∀ p', ((n ≠ [] ∧ p = []) → p' = [47]) → ((n = [] ∨ p ≠ []) → p' = p) → P.urlunparse (s, n, p', a, q, f) = w := by
      intro p' h2 h3; rw [← hw]
      by_cases h4 : p = [] ∧ n ≠ []
      · rw [if_pos h4, h2 ⟨h4.2, h4.1⟩]; rfl
      · rw [if_neg h4, h3 (by by_cases h5 : n = []; exact .inl h5; exact .inr fun h6 => h4 ⟨h6, h5⟩)]
    refine ⟨match latin1 w with | .error e => .error e | .ok b => P.urljoin r.fullUrl (b.flatMap (quoteSpec punctuation)), ⟨s, n, p, a, q, f, h, fun p' h2 h3 => ?_⟩, ?_, ?_⟩
    · rw [hp p' h2 h3]
      constructor
      · intro h4; unfold latin1; rw [if_pos (by simpa using h4), show quoteSpec punctuation = sent from funext sent_is]
      · rintro ⟨c, h4, h5⟩; unfold latin1
        rw [if_neg (fun h9 => by have := List.all_eq_true.1 h9 c h4; simp at this; omega)]; exact ⟨_, rfl⟩
    · cases latin1 w with
      | error e1 => intro e h2; dsimp only at h2 ⊢; injection h2 with h2; rw [h2]
      | ok b => intro e h2; dsimp only at h2 ⊢; rw [h2]
    · intro u hu
      cases hl : latin1 w with
      | error e1 => rw [hl] at hu; cases hu
      | ok b =>
        rw [hl] at hu; dsimp only at hu ⊢; rw [hu]
        refine ⟨fun h2 => by simp only [h2], fun url m hh h2 => ?_⟩
        simp only [h2]
        cases r.redirects with
        | none =>
          refine ⟨fun h3 => ?_, fun _ _ => ⟨_, rfl, by simp [dget, dget_dset], fun x hx => by simp [dget, dset, Ne.symm hx]⟩⟩
          simp [dget] at h3
        | some d =>
          simp only [Option.getD_some]
          have e3 : (dget d u).getD 0 ≥ 4 ↔ ∃ n, dget d u = some n ∧ 4 ≤ n := by cases dget d u <;> simp
          refine ⟨fun h3 => by rw [if_pos (by rw [e3]; exact h3)], fun h3 h4 => ?_⟩
          rw [if_neg]
          · exact ⟨_, rfl, by rw [dget_dset, if_pos rfl], fun x hx => by rw [dget_dset, if_neg (Ne.symm hx)]⟩
          · rw [e3]; rintro (⟨n, h5, h6⟩ | h5)
            · have := h3 n h5; omega
            · omega

/-! ## `AbstractBasicAuthHandler._parse_realm` (`:950-969`, with the expression of `:930-940`) -/

def blank (c : Nat) : Bool := c == 32 || c == 9
def isQuote (c : Nat) : Bool := c == 34 || c == 39
/-- After the scheme and the white space: `realm=(["']?)([^"']*)\\2`; the quote, the realm and the rest -/
def realmAt (t : T) : Option (Option Nat × T × T) :=
  if (t.take 6).map lowerA = cs "realm=" then
    let t := t.drop 6
    match t with
    | c :: r =>
      if isQuote c then
        let v := r.takeWhile fun x => !isQuote x
        match r.dropWhile fun x => !isQuote x with
        | d :: r' => if d = c then some (some c, v, r') else some (none, [], t)
        | [] => some (none, [], t)
      else some (none, t.takeWhile fun x => !isQuote x, t.dropWhile fun x => !isQuote x)
    | [] => some (none, [], [])
  else none
where lowerA (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
/-- After `^` or the comma: the scheme, the quote, the realm and the rest -/
def chalAt (t : T) : Option (T × Option Nat × T × T) :=
  let t := t.dropWhile blank
  let scheme := t.takeWhile fun c => !(blank c || c == 44)
  let t := t.drop scheme.length
  let ws := t.takeWhile blank
  if scheme = [] ∨ ws = [] then none
  else (realmAt (t.drop ws.length)).map fun r => (scheme, r)
/-- `rx.finditer`: a list of what each match has; `start` says that the text is at its beginning. -/
def challenges : (fuel : Nat) → (start : Bool) → T → List (T × Option Nat × T)
  | 0, _, _ => []
  | n + 1, start, t =>
    match (if start then chalAt t else none).or (match t with | 44 :: r => chalAt r | _ => none) with
    | some (s, q, v, r) => (s, q, v) :: challenges n false r
    | none => match t with
      | [] => []
      | _ :: r => challenges n false r

/-- The pairs that are yielded, the number of warnings, and whether IndexError ends them -/
def parseRealm (ws : T → List T) (header : T) : List (T × Option T) × Nat × Bool :=
  let found := challenges (header.length + 1) true header
  let warned := (found.filter fun p => p.2.1.isNone).length
  let out := found.map fun p => (p.1, some p.2.2)
  if found = [] then
    if header ≠ [] then match ws header with
      | scheme :: _ => ([(scheme, none)], 0, false)
      | [] => ([], 0, true)
    else ([([], none)], 0, false)
  else (out, warned, false)

/-- The realm at the beginning of `t`, and what is left: a value in two same quotes; else what is there up
to a quote or the end; for a quote that has no partner this is nothing. -/
def Value (t : T) (q : Option Nat) (v rest : T) : Prop := (∀ c ∈ v, isQuote c = false) ∧
  ((∃ c, isQuote c = true ∧ q = some c ∧ t = c :: (v ++ c :: rest)) ∨
   (q = none ∧ t = v ++ rest ∧ (∀ c, rest.head? = some c → isQuote c = true) ∧ ¬∃ c v' r', isQuote c = true ∧ t = c :: (v' ++ c :: r') ∧ ∀ x ∈ v', isQuote x = false))
/-- A challenge at the beginning of `t`: at the start of the header, or after a comma: white space, a
scheme, white space, `realm=` in any case, and the value. -/
def Challenge (start : Bool) (t s : T) (q : Option Nat) (v rest : T) : Prop := ∃ u a b n x,
  (t = 44 :: u ∨ (start = true ∧ t = u)) ∧ u = a ++ s ++ b ++ n ++ x ∧ (∀ c ∈ a, blank c = true) ∧
  s ≠ [] ∧ (∀ c ∈ s, blank c = false ∧ c ≠ 44) ∧ b ≠ [] ∧ (∀ c ∈ b, blank c = true) ∧
  n.map realmAt.lowerA = cs "realm=" ∧ Value x q v rest
/-- The challenges of a text from the left, each one after the end of the one before -/
inductive Reads : Bool → T → List (T × Option Nat × T) → Prop
  | nil {start} : (∀ s q v r, ¬Challenge start [] s q v r) → Reads start [] []
  | skip {start c t l} : (∀ s q v r, ¬Challenge start (c :: t) s q v r) → Reads false t l → Reads start (c :: t) l
  | take {start t s q v r l} : Challenge start t s q v r → Reads false r l → Reads start t ((s, q, v) :: l)
/-- **`_parse_realm(header)`** yields the scheme and the realm of each challenge that is read in the
header, with a warning for each one without quotes; if there is none, the first word and None, or `''` and
None for an empty header; a header that is only white space is an IndexError. -/
def ParseRealmSpec (F : (T → List T) → T → List (T × Option T) × Nat × Bool) : Prop := ∀ ws h,
  (∃ l, Reads true h l) ∧ ∀ l, Reads true h l →
    (l ≠ [] → F ws h = (l.map (fun p => (p.1, some p.2.2)), l.countP (fun p => p.2.1.isNone), false)) ∧
    (l = [] → (h = [] → F ws h = ([([], none)], 0, false)) ∧
      (h ≠ [] → (∀ w r, ws h = w :: r → F ws h = ([(w, none)], 0, false)) ∧ (ws h = [] → F ws h = ([], 0, true))))

theorem takeW_drop {p : Nat → Bool} {a b : T} (ha : ∀ c ∈ a, p c = true) (hb : ∀ c, b.head? = some c → p c = false) :
    (a ++ b).takeWhile p = a ∧ (a ++ b).dropWhile p = b := ⟨(Wo.dropW_split p a b ha hb).2, (Wo.dropW_split p a b ha hb).1⟩
theorem tw_all (p : Nat → Bool) : ∀ (t : T), ∀ c ∈ t.takeWhile p, p c = true
  | [], c, h => by simp at h
  | x :: t, c, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · rename_i h1; rcases List.mem_cons.1 h with rfl | h
      · exact h1
      · exact tw_all p t c h
    · cases h
theorem dw_head (p : Nat → Bool) (t : T) : ∀ c, (t.dropWhile p).head? = some c → p c = false := Wo.dropW_head p t

theorem value_iff (t : T) (q : Option Nat) (v rest : T) (n : T) (hn : n.map realmAt.lowerA = cs "realm=") :
    realmAt (n ++ t) = some (q, v, rest) ↔ Value t q v rest := by
  have hl : n.length = 6 := by have := congrArg List.length hn; rw [List.length_map] at this; exact this
  have e1 : (n ++ t).take 6 = n := by rw [← hl, List.take_left]
  have e2 : (n ++ t).drop 6 = t := by rw [← hl, List.drop_left]
  unfold realmAt
  rw [e1, if_pos hn, e2]
  unfold Value
  cases t with
  | nil =>
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; simp
    · rintro ⟨_, ⟨c, _, _, h⟩ | ⟨h1, h2, _⟩⟩
      · cases h
      · have := List.append_eq_nil_iff.1 h2.symm; exact ⟨h1.symm, this.1.symm, this.2.symm⟩
  | cons c r =>
    dsimp only
    by_cases hc : isQuote c = true
    · rw [if_pos hc]
      have hsplit : r.takeWhile (fun x => !isQuote x) ++ r.dropWhile (fun x => !isQuote x) = r := List.takeWhile_append_dropWhile
      have hall := tw_all (fun x => !isQuote x) r
      have hhead := dw_head (fun x => !isQuote x) r
      generalize r.takeWhile (fun x => !isQuote x) = w at *
      generalize r.dropWhile (fun x => !isQuote x) = z at *
      subst hsplit
      simp only [Bool.not_eq_true', Bool.not_eq_false'] at hall hhead
      -- the parts of `r` up to its first quote are these
      have uniq : ∀ v' c' r', w ++ z = v' ++ c' :: r' → (∀ x ∈ v', isQuote x = false) → isQuote c' = true → v' = w ∧ z = c' :: r' := by
        intro v' c' r' h1 h2 h3
        have a1 := takeW_drop (p := fun x => !isQuote x) (a := w) (b := z) (fun x hx => by simp [hall x hx]) (fun x hx => by simp [hhead x hx])
        have a2 := takeW_drop (p := fun x => !isQuote x) (a := v') (b := c' :: r') (fun x hx => by simp [h2 x hx]) (fun x hx => by simp at hx; subst hx; simp [h3])
        rw [h1] at a1; exact ⟨a2.1.symm.trans a1.1, a1.2.symm.trans a2.2⟩
      have pair : (∃ r', z = c :: r') ↔ ∃ c' v' r', isQuote c' = true ∧ c :: (w ++ z) = c' :: (v' ++ c' :: r') ∧ ∀ x ∈ v', isQuote x = false := by
        constructor
        · rintro ⟨r', rfl⟩; exact ⟨c, w, r', hc, rfl, hall⟩
        · rintro ⟨c', v', r', h1, h2, h3⟩; injection h2 with h2 h4; subst h2; exact ⟨r', (uniq _ _ _ h4 h3 h1).2⟩
      have none_case : (¬∃ r', z = c :: r') → (some ((none : Option Nat), ([] : T), c :: (w ++ z)) = some (q, v, rest) ↔ (∀ c ∈ v, isQuote c = false) ∧
          ((∃ c_1, isQuote c_1 = true ∧ q = some c_1 ∧ c :: (w ++ z) = c_1 :: (v ++ c_1 :: rest)) ∨
           (q = none ∧ c :: (w ++ z) = v ++ rest ∧ (∀ c, rest.head? = some c → isQuote c = true) ∧ ¬∃ c_1 v' r', isQuote c_1 = true ∧ c :: (w ++ z) = c_1 :: (v' ++ c_1 :: r') ∧ ∀ x ∈ v', isQuote x = false))) := by
        intro hz
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨by simp, .inr ⟨rfl, rfl, by simp [hc], fun h => hz (pair.2 h)⟩⟩
        · rintro ⟨h1, ⟨c', h2, h3, h4⟩ | ⟨h2, h3, _, _⟩⟩
          · exact absurd (pair.2 ⟨c', v, rest, h2, h4, h1⟩) hz
          · cases v with
            | nil => exact ⟨h2.symm, rfl, h3⟩
            | cons x v => injection h3 with h3 h4; subst h3; rw [h1 c (by simp)] at hc; cases hc
      cases z with
      | nil => exact none_case (by simp)
      | cons d r' =>
        dsimp only
        by_cases e : d = c
        · subst e
          rw [if_pos rfl]
          simp only [Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, rfl⟩; exact ⟨hall, .inl ⟨d, hc, rfl, rfl⟩⟩
          · rintro ⟨h1, ⟨c', h2, h3, h4⟩ | ⟨_, _, _, h5⟩⟩
            · injection h4 with h4 h5; subst h4
              obtain ⟨h6, h7⟩ := uniq _ _ _ h5 h1 h2
              injection h7 with _ h7; exact ⟨h3.symm, h6.symm, h7⟩
            · exact absurd (pair.1 ⟨r', rfl⟩) h5
        · rw [if_neg e]; exact none_case (by rintro ⟨x, h⟩; injection h with h; exact e h)
    · rw [if_neg hc]
      simp only [Option.some.injEq, Prod.mk.injEq]
      have np : ¬∃ c' v' r', isQuote c' = true ∧ c :: r = c' :: (v' ++ c' :: r') ∧ ∀ x ∈ v', isQuote x = false := by
        rintro ⟨c', _, _, h1, h2, _⟩; injection h2 with h2; subst h2; exact hc h1
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨fun x hx => by simpa using tw_all _ _ x hx, .inr ⟨rfl, List.takeWhile_append_dropWhile.symm, fun x hx => by simpa using dw_head _ _ x hx, np⟩⟩
      · rintro ⟨h1, ⟨c', h2, h3, h4⟩ | ⟨h2, h3, h4, _⟩⟩
        · exact absurd ⟨c', v, rest, h2, h4, h1⟩ np
        · have := takeW_drop (p := fun x => !isQuote x) (a := v) (b := rest) (fun x hx => by simp [h1 x hx]) (fun x hx => by simp [h4 x hx])
          rw [h3]; exact ⟨h2.symm, this.1, this.2⟩

/-- What follows `^` or the comma -/
def Body302 (u s : T) (q : Option Nat) (v rest : T) : Prop := ∃ a b n x, u = a ++ s ++ b ++ n ++ x ∧ (∀ c ∈ a, blank c = true) ∧
  s ≠ [] ∧ (∀ c ∈ s, blank c = false ∧ c ≠ 44) ∧ b ≠ [] ∧ (∀ c ∈ b, blank c = true) ∧ n.map realmAt.lowerA = cs "realm=" ∧ Value x q v rest
theorem name_head {n : T} (hn : n.map realmAt.lowerA = cs "realm=") (x : T) : ∀ c, (n ++ x).head? = some c → blank c = false := by
  cases n with
  | nil => cases hn
  | cons d n =>
    intro c hc; simp at hc; subst hc
    have h : realmAt.lowerA d = 114 := by injection hn
    cases hb : blank d with
    | false => rfl
    | true => unfold blank at hb; simp at hb; rcases hb with rfl | rfl <;> cases h
theorem chal_iff (u s : T) (q : Option Nat) (v rest : T) : chalAt u = some (s, q, v, rest) ↔ Body302 u s q v rest := by
  constructor
  · intro h
    unfold chalAt at h
    dsimp only at h
    have h1 : u.takeWhile blank ++ u.dropWhile blank = u := List.takeWhile_append_dropWhile
    have ha := tw_all blank u; have hh := dw_head blank u
    generalize u.takeWhile blank = a at h1 ha
    generalize u.dropWhile blank = t at h h1 hh
    have h2 : t.takeWhile (fun c => !(blank c || c == 44)) ++ t.dropWhile (fun c => !(blank c || c == 44)) = t := List.takeWhile_append_dropWhile
    have hs := tw_all (fun c => !(blank c || c == 44)) t
    generalize t.takeWhile (fun c => !(blank c || c == 44)) = s' at h h2 hs
    generalize t.dropWhile (fun c => !(blank c || c == 44)) = t2 at h2
    subst h2
    rw [List.drop_left] at h
    have h3 : t2.takeWhile blank ++ t2.dropWhile blank = t2 := List.takeWhile_append_dropWhile
    have hb := tw_all blank t2
    generalize t2.takeWhile blank = b at h h3 hb
    generalize t2.dropWhile blank = t3 at h3
    subst h3
    rw [List.drop_left] at h
    split at h
    · cases h
    · rename_i h4; simp only [not_or] at h4
      cases hr : realmAt t3 with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hn : (t3.take 6).map realmAt.lowerA = cs "realm=" := by
          unfold realmAt at hr; by_cases h5 : (t3.take 6).map realmAt.lowerA = cs "realm="
          · exact h5
          · rw [if_neg h5] at hr; cases hr
        refine ⟨a, b, t3.take 6, t3.drop 6, by rw [← h1]; simp [List.append_assoc], ha, h4.1, fun c hc => by simpa using hs c hc, h4.2, hb, hn, ?_⟩
        rw [← value_iff _ _ _ _ _ hn, List.take_append_drop]; exact hr
  · rintro ⟨a, b, n, x, rfl, ha, hs, hs2, hb, hb2, hn, hv⟩
    have hbh : ∀ c, (b ++ (n ++ x)).head? = some c → blank c = true := by
      cases b with
      | nil => exact absurd rfl hb
      | cons d b => intro c hc; simp at hc; subst hc; exact hb2 d (by simp)
    have hsh : ∀ c, (s ++ (b ++ (n ++ x))).head? = some c → blank c = false := by
      cases s with
      | nil => exact absurd rfl hs
      | cons d s => intro c hc; simp at hc; subst hc; exact (hs2 d (by simp)).1
    unfold chalAt
    simp only [List.append_assoc]
    rw [(takeW_drop ha hsh).2]
    have e2 := (takeW_drop (p := fun c => !(blank c || c == 44)) (a := s) (b := b ++ (n ++ x)) (fun c hc => by simp [hs2 c hc]) (fun c hc => by simp [hbh c hc])).1
    simp only [e2, List.drop_left]
    rw [(takeW_drop hb2 (name_head hn x)).1, if_neg (by simp [hs, hb]), List.drop_left, (value_iff x q v rest n hn).2 hv]; rfl

/-- The match after a comma -/
def afterComma (t : T) : Option (T × Option Nat × T × T) := match t with | 44 :: r => chalAt r | _ => none
theorem comma_iff (t s : T) (q : Option Nat) (v rest : T) : afterComma t = some (s, q, v, rest) ↔ ∃ u, t = 44 :: u ∧ Body302 u s q v rest := by
  unfold afterComma; split
  · rename_i u; rw [chal_iff]; exact ⟨fun h => ⟨u, rfl, h⟩, fun ⟨u, h, h3⟩ => by injection h with _ h; subst h; exact h3⟩
  · rename_i h; exact ⟨(fun h => by cases h), fun ⟨u, h3, _⟩ => absurd h3 (h u)⟩
/-- The match at one place -/
def matchAt (start : Bool) (t : T) : Option (T × Option Nat × T × T) := (if start then chalAt t else none).or (afterComma t)
theorem body_comma {u s : T} {q : Option Nat} {v rest : T} (h : Body302 u s q v rest) : u.head? ≠ some 44 := by
  obtain ⟨a, b, n, x, rfl, ha, hs, hs2, _⟩ := h
  intro e
  cases a with
  | cons c a => simp at e; subst e; exact absurd (ha 44 (by simp)) (by decide)
  | nil => cases s with
    | nil => exact hs rfl
    | cons c s => simp at e; subst e; exact (hs2 44 (by simp)).2 rfl
theorem match_iff (start : Bool) (t s : T) (q : Option Nat) (v rest : T) : matchAt start t = some (s, q, v, rest) ↔ Challenge start t s q v rest := by
  have h1 : Challenge start t s q v rest ↔ (start = true ∧ Body302 t s q v rest) ∨ ∃ u, t = 44 :: u ∧ Body302 u s q v rest := by
    unfold Challenge Body302
    constructor
    · rintro ⟨u, a, b, n, x, h | ⟨h, rfl⟩, h2⟩
      · exact .inr ⟨u, h, a, b, n, x, h2⟩
      · exact .inl ⟨h, a, b, n, x, h2⟩
    · rintro (⟨h, a, b, n, x, h2⟩ | ⟨u, h, a, b, n, x, h2⟩)
      · exact ⟨t, a, b, n, x, .inr ⟨h, rfl⟩, h2⟩
      · exact ⟨u, a, b, n, x, .inl h, h2⟩
  rw [h1]; unfold matchAt
  have h2 := comma_iff t s q v rest
  cases start with
  | false => simp only [Bool.false_eq_true, if_false, Option.none_or, false_and, false_or]; exact h2
  | true =>
    simp only [if_true, true_and]
    cases hc : chalAt t with
    | none =>
      rw [Option.none_or, h2]
      exact ⟨.inr, fun h => h.resolve_left fun h => by rw [(chal_iff _ _ _ _ _).2 h] at hc; cases hc⟩
    | some y =>
      obtain ⟨s', q', v', r'⟩ := y
      have hb := (chal_iff _ _ _ _ _).1 hc
      rw [Option.some_or, ← hc, chal_iff]
      exact ⟨.inl, fun h => h.resolve_right fun ⟨u, h, _⟩ => body_comma hb (by rw [h]; rfl)⟩
theorem challenge_shorter {start : Bool} {t s : T} {q : Option Nat} {v rest : T} (h : Challenge start t s q v rest) : rest.length < t.length := by
  obtain ⟨u, a, b, n, x, h1, rfl, _, hs, _, _, _, _, _, h2⟩ := h
  have : x.length ≥ rest.length := by
    rcases h2 with ⟨c, _, _, rfl⟩ | ⟨_, rfl, _⟩ <;> simp <;> omega
  have := List.length_pos_iff.2 hs
  rcases h1 with rfl | ⟨_, rfl⟩ <;> simp <;> omega

def nextC (n : Nat) : T → List (T × Option Nat × T) | [] => [] | _ :: r => challenges n false r
theorem reads_iff : ∀ (n : Nat) (start : Bool) (t : T), t.length < n → ∀ l, Reads start t l ↔ l = challenges n start t
  | 0, _, _, h, _ => absurd h (by omega)
  | n + 1, start, t, h, l => by
    have e : challenges (n + 1) start t = match matchAt start t with
        | some (s, q, v, r) => (s, q, v) :: challenges n false r
        | none => nextC n t := by cases t <;> rfl
    rw [e]
    cases hm : matchAt start t with
    | some y =>
      obtain ⟨s, q, v, r⟩ := y
      have hc := (match_iff _ _ _ _ _ _).1 hm
      have hr := challenge_shorter hc
      dsimp only
      constructor
      · intro hR
        cases hR with
        | nil h1 => exact absurd hc (h1 _ _ _ _)
        | skip h1 => exact absurd hc (h1 _ _ _ _)
        | take h1 h2 =>
          have h3 := (match_iff _ _ _ _ _ _).2 h1
          rw [hm] at h3; simp only [Option.some.injEq, Prod.mk.injEq] at h3
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
          rw [(reads_iff n false r (by omega) _).1 h2]
      · rintro rfl; exact .take hc ((reads_iff n false r (by omega) _).2 rfl)
    | none =>
      have hc : ∀ s q v r, ¬Challenge start t s q v r := fun s q v r h1 => by rw [(match_iff _ _ _ _ _ _).2 h1] at hm; cases hm
      cases t with
      | nil =>
        dsimp only [nextC]
        constructor
        · intro hR
          cases hR with
          | nil => rfl
          | take h1 => exact absurd h1 (hc _ _ _ _)
        · rintro rfl; exact .nil hc
      | cons c t =>
        dsimp only [nextC]
        simp only [List.length_cons] at h
        constructor
        · intro hR
          cases hR with
          | skip _ h2 => exact (reads_iff n false t (by omega) _).1 h2
          | take h1 => exact absurd h1 (hc _ _ _ _)
        · rintro rfl; exact .skip hc ((reads_iff n false t (by omega) _).2 rfl)

theorem parseRealm_spec : ParseRealmSpec parseRealm := by
  intro ws h
  have hr := reads_iff (h.length + 1) true h (by omega)
  refine ⟨⟨_, (hr _).2 rfl⟩, fun l hl => ?_⟩
  have hl := (hr l).1 hl
  unfold parseRealm
  rw [← hl]
  refine ⟨fun h1 => by simp only [h1, if_false, List.countP_eq_length_filter], fun h1 => ⟨fun h2 => by subst h2; simp [h1], fun h2 => ⟨fun w r h3 => ?_, fun h3 => ?_⟩⟩⟩
  · simp only [h1, h2, h3, if_true, ne_eq, not_false_iff]
  · simp only [h1, h2, h3, if_true, ne_eq, not_false_iff]

end PyLean.CoreLibs.ValMod.Uq
