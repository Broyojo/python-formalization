import PyLean.CoreLibs.ValMod.UqOpen2

/-! # `proxy_open`, `redirect_request` and `add_handler` of `Lib/urllib/request.py` on actual values -/

namespace PyLean.CoreLibs.ValMod.Uq

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

/-! ## `ProxyHandler.proxy_open` (`:777-803`, with `Request.set_proxy`, `:358-364`) -/

/-- The parts of a request that a proxy changes; `full` is its URL. -/
structure Rx where
  type : T
  host : T
  tunnel : Option T
  selector : T
  full : T
  headers : Hd
deriving DecidableEq

/-- `bypass` is `proxy_bypass`, `unq` is `unquote`; the last part is whether
`parent.open(req, timeout=req.timeout)` is called and returned, else None is. -/
def proxyOpen (cap unq : T → T) (utf8 : T → Except V (List Nat)) (b64 : List Nat → T) (bypass : T → Bool) (r : Rx) (proxy : T) : Except V (Rx × Bool) := do
  let origType := r.type
  let (proxyType, user, password, hostport) ← parseProxy proxy
  let proxyType := proxyType.getD origType
  if r.host ≠ [] ∧ bypass r.host = true then return (r, false)
  let r ← (match user, password with
    | some (a :: u), some (b :: p) => do
      let userPass := unq (a :: u) ++ cs ":" ++ unq (b :: p)
      let creds := b64 (← utf8 userPass)
      return { r with headers := dset r.headers (cap (cs "Proxy-authorization")) (cs "Basic " ++ creds) }
    | _, _ => return r : Except V Rx)
  let hostport := unq hostport
  let r := if r.type = cs "https" ∧ r.tunnel.getD [] = [] then { r with tunnel := some r.host, host := hostport }
    else { r with type := proxyType, selector := r.full, host := hostport }
  if origType = proxyType ∨ origType = cs "https" then return (r, false)
  return (r, true)

/-- The request `r'` is `r` sent to the host `h` of a proxy of the type `s`: an https request that has no
tunnel yet gets one to its own host; every other one asks the proxy for its whole URL. -/
def Through (r r' : Rx) (s h : T) : Prop :=
  r'.host = h ∧ r'.full = r.full ∧
  ((r.type = cs "https" ∧ (r.tunnel = none ∨ r.tunnel = some [])) → r'.tunnel = some r.host ∧ r'.type = r.type ∧ r'.selector = r.selector) ∧
  (¬(r.type = cs "https" ∧ (r.tunnel = none ∨ r.tunnel = some [])) → r'.tunnel = r.tunnel ∧ r'.type = s ∧ r'.selector = r.full)

/-- **`proxy_open(req, proxy, type)`** for a proxy with the scheme `s?`, a user, a password and a host, by
the grammar of `_parse_proxy`: nothing for a host that is bypassed; else the request goes `Through` the
unquoted host, with the header Proxy-authorization for a user and a password that are not empty, both
unquoted, and no other change of the headers; it is opened anew exactly if the proxy has another type
than the request, and this is not https. -/
def ProxyOpenSpec (F : (T → T) → (T → T) → (T → Except V (List Nat)) → (List Nat → T) → (T → Bool) → Rx → T → Except V (Rx × Bool)) : Prop :=
  ∀ cap unq utf8 b64 bypass r proxy,
    (∀ e, parseProxy proxy = .error e → F cap unq utf8 b64 bypass r proxy = .error e) ∧
    ∀ scheme user pw h, parseProxy proxy = .ok (scheme, user, pw, h) →
      (r.host ≠ [] → bypass r.host = true → F cap unq utf8 b64 bypass r proxy = .ok (r, false)) ∧
      ((r.host = [] ∨ bypass r.host = false) →
        ((user.getD [] = [] ∨ pw.getD [] = []) → ∃ r' b, F cap unq utf8 b64 bypass r proxy = .ok (r', b) ∧
          Through r r' (scheme.getD r.type) (unq h) ∧ r'.headers = r.headers ∧ (b = true ↔ scheme.getD r.type ≠ r.type ∧ r.type ≠ cs "https")) ∧
        ∀ u p, user = some u → pw = some p → u ≠ [] → p ≠ [] →
          (∀ e, utf8 (unq u ++ 58 :: unq p) = .error e → F cap unq utf8 b64 bypass r proxy = .error e) ∧
          ∀ v, Basic utf8 b64 (unq u) (unq p) v → ∃ r' b, F cap unq utf8 b64 bypass r proxy = .ok (r', b) ∧
            Through r r' (scheme.getD r.type) (unq h) ∧ SetAll r.headers [cap (cs "Proxy-authorization")] v r'.headers ∧
            (b = true ↔ scheme.getD r.type ≠ r.type ∧ r.type ≠ cs "https"))

/-- The last lines of the body -/
def goOn (r : Rx) (s h : T) : Rx × Bool :=
  let r' := if r.type = cs "https" ∧ r.tunnel.getD [] = [] then { r with tunnel := some r.host, host := h } else { r with type := s, selector := r.full, host := h }
  if r.type = s ∨ r.type = cs "https" then (r', false) else (r', true)
theorem goOn_is (r r0 : Rx) (s h : T) (h0 : r0.type = r.type ∧ r0.host = r.host ∧ r0.tunnel = r.tunnel ∧ r0.selector = r.selector ∧ r0.full = r.full) :
    Through r (goOn r0 s h).1 s h ∧ (goOn r0 s h).1.headers = r0.headers ∧ ((goOn r0 s h).2 = true ↔ s ≠ r.type ∧ r.type ≠ cs "https") := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h0
  have ht : r0.tunnel.getD [] = [] ↔ r.tunnel = none ∨ r.tunnel = some [] := by rw [h3]; cases r.tunnel <;> simp
  unfold goOn Through
  simp only [ht, h1]
  by_cases e : r.type = cs "https" ∧ (r.tunnel = none ∨ r.tunnel = some [])
  · simp only [e, and_self, if_true, or_true, not_true, false_implies, true_implies, ne_eq, and_false, h2, h4, h5, Bool.false_eq_true]
  · have e2 : (r.type = s ∨ r.type = cs "https") ↔ ¬(s ≠ r.type ∧ r.type ≠ cs "https") := by
      constructor
      · rintro (h | h) ⟨h6, h7⟩
        · exact h6 h.symm
        · exact h7 h
      · intro h; by_cases h6 : r.type = s
        · exact .inl h6
        · by_cases h7 : r.type = cs "https"
          · exact .inr h7
          · exact absurd ⟨Ne.symm h6, h7⟩ h
    simp only [e, if_false, false_implies, not_false_iff, true_implies]
    by_cases h6 : s ≠ r.type ∧ r.type ≠ cs "https"
    · rw [if_neg (fun h => e2.1 h h6)]; exact ⟨⟨rfl, h5, trivial, h3, rfl, h5⟩, rfl, ⟨fun _ => h6, fun _ => rfl⟩⟩
    · rw [if_pos (e2.2 h6)]; exact ⟨⟨rfl, h5, trivial, h3, rfl, h5⟩, rfl, by simp only [h6, Bool.false_eq_true]⟩

theorem proxyOpen_spec : ProxyOpenSpec proxyOpen := by
  intro cap unq utf8 b64 bypass r proxy
  refine ⟨fun e h => by unfold proxyOpen; rw [h]; rfl, fun scheme user pw h hp => ⟨fun h1 h2 => ?_, fun h1 => ⟨fun h2 => ?_, fun u p hu hw h3 h4 => ?_⟩⟩⟩
  · unfold proxyOpen; rw [hp]; simp only [bind, Except.bind, h1, h2, ne_eq, not_false_iff, and_self, if_true]; rfl
  all_goals have h1' : ¬(r.host ≠ [] ∧ bypass r.host = true) := by rintro ⟨a, b⟩; rcases h1 with h | h; exact a h; rw [h] at b; cases b
  · have g := goOn_is r r (scheme.getD r.type) (unq h) ⟨rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨_, _, ?_, g.1, g.2.1, g.2.2⟩
    unfold proxyOpen goOn; rw [hp]
    simp only [bind, Except.bind, h1', if_false]
    rcases user with _ | _ | ⟨a, u⟩ <;> rcases pw with _ | _ | ⟨b, p⟩ <;> first
      | (simp at h2; done)
      | (dsimp only [pure, Except.pure]; split <;> split <;> rfl)
  · subst hu hw
    obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil h3
    obtain ⟨b, p, rfl⟩ := List.exists_cons_of_ne_nil h4
    have e0 : unq (a :: u) ++ cs ":" ++ unq (b :: p) = unq (a :: u) ++ 58 :: unq (b :: p) := by simp [show cs ":" = [58] from rfl]
    refine ⟨fun e he => ?_, ?_⟩
    · unfold proxyOpen; rw [hp]; simp only [bind, Except.bind, h1', if_false, e0, he]
    · rintro v ⟨bs, hb, rfl⟩
      have g := goOn_is r { r with headers := dset r.headers (cap (cs "Proxy-authorization")) (cs "Basic " ++ b64 bs) } (scheme.getD r.type) (unq h) ⟨rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨_, _, ?_, g.1, by rw [g.2.1]; exact setAll_foldl _ [_] _, g.2.2⟩
      unfold proxyOpen goOn; rw [hp]
      simp only [bind, Except.bind, h1', if_false, e0, hb]
      dsimp only [pure, Except.pure]; split <;> split <;> rfl

/-! ## `HTTPRedirectHandler.redirect_request` (`:623-656`) -/

/-- `t.replace(' ', '%20')` -/
def noBlanks : T → T
  | [] => []
  | c :: t => if c = 32 then cs "%20" ++ noBlanks t else c :: noBlanks t
/-- The arguments of the new `Request`: the URL, the method and the headers; its origin_req_host is that
of the request, and unverifiable is true. `none` is the HTTPError. -/
def redirect (lw : T → T) (code : Int) (m : T) (headers : Hd) (newurl : T) : Option (T × T × Hd) :=
  if ¬((code ∈ [301, 302, 303, 307, 308] ∧ m ∈ [cs "GET", cs "HEAD"]) ∨ (code ∈ [301, 302, 303] ∧ m = cs "POST")) then none
  else
    let newurl := noBlanks newurl
    let newheaders := headers.filter fun p => !decide (lw p.1 ∈ [cs "content-length", cs "content-type"])
    some (newurl, if m = cs "HEAD" then cs "HEAD" else cs "GET", newheaders)

/-- **`redirect_request`**: 301, 302 and 303 are followed for GET, HEAD and POST, 307 and 308 for GET and
HEAD only; all else is the HTTPError. The new request is HEAD for HEAD and else GET; its URL has %20 where
there was a space; and it has the redirected headers, in their order, without Content-Length and
Content-Type in any case. -/
def RedirectSpec (F : (T → T) → Int → T → Hd → T → Option (T × T × Hd)) : Prop := ∀ lw code m headers,
  (∀ url, F lw code m headers url ≠ none ↔ (code = 301 ∨ code = 302 ∨ code = 303 ∨ code = 307 ∨ code = 308) ∧
    (m = cs "GET" ∨ m = cs "HEAD" ∨ (m = cs "POST" ∧ code ≠ 307 ∧ code ≠ 308))) ∧
  ∀ parts u m' h, (∀ p ∈ parts, 32 ∉ p) → parts ≠ [] → F lw code m headers (TextLibs.Url.joinWith [32] parts) = some (u, m', h) →
    u = TextLibs.Url.joinWith [37, 50, 48] parts ∧ (m = cs "HEAD" → m' = cs "HEAD") ∧ (m ≠ cs "HEAD" → m' = cs "GET") ∧
    h.Sublist headers ∧ ∀ p, h.count p = if lw p.1 = cs "content-length" ∨ lw p.1 = cs "content-type" then 0 else headers.count p

theorem noBlanks_id : ∀ (t r : T), 32 ∉ t → noBlanks (t ++ r) = t ++ noBlanks r
  | [], _, _ => rfl
  | c :: t, r, h => by
    have h1 : ¬c = 32 := fun e => h (by simp [e]); have h2 : 32 ∉ t := fun e => h (by simp [e])
    rw [List.cons_append, noBlanks, if_neg h1, noBlanks_id t r h2]; rfl
theorem noBlanks_join : ∀ (ps : List T), (∀ p ∈ ps, 32 ∉ p) → noBlanks (TextLibs.Url.joinWith [32] ps) = TextLibs.Url.joinWith [37, 50, 48] ps
  | [], _ => rfl
  | [p], h => by have := noBlanks_id p [] (h p (by simp)); simpa [TextLibs.Url.joinWith, noBlanks] using this
  | p :: q :: ps, h => by
    have ih := noBlanks_join (q :: ps) fun x hx => h x (by simp [hx])
    simp only [TextLibs.Url.joinWith, List.append_assoc]
    rw [noBlanks_id p _ (h p (by simp)), List.singleton_append, noBlanks, if_pos rfl, ih]; rfl

theorem redirect_spec : RedirectSpec redirect := by
  intro lw code m headers
  refine ⟨fun url => ?_, fun parts u m' h hp hne hr => ?_⟩
  · have e1 : cs "GET" ≠ cs "HEAD" := by decide
    unfold redirect
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    split
    · rename_i h; simp only [ne_eq, not_true, false_iff]; grind
    · rename_i h; simp only [ne_eq, reduceCtorEq, not_false_iff, true_iff]; grind
  · unfold redirect at hr
    split at hr
    · cases hr
    · injection hr with hr; simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      refine ⟨noBlanks_join parts hp, fun h => by rw [if_pos h], fun h => by rw [if_neg h], List.filter_sublist, fun p => ?_⟩
      split
      · rename_i h; rw [List.count_eq_zero, List.mem_filter]; rintro ⟨_, h2⟩; simp at h2; grind
      · rename_i h; exact List.count_filter (by simpa using h)

/-! ## `OpenerDirector.add_handler` (`:406-453`) -/

/-- The kind of an error: a number, or a text that is none -/
abbrev Kind := Int ⊕ T
/-- Where a handler is filed: `handle_open[p]`, `process_response[p]`, `process_request[p]`, `handle_error[p][k]` -/
inductive Place | openP (p : T) | response (p : T) | request (p : T) | error (p : T) (k : Kind)
deriving DecidableEq
def findChr (c : Nat) (t : T) : Int := if c ∈ t then ((t.takeWhile (· ≠ c)).length : Int) else -1
/-- `int` is `int()` of a text, `none` for a ValueError. The place of the method `meth`, `none` for `continue`. -/
def place (int : T → Option Int) (meth : T) : Option Place :=
  if meth ∈ [cs "redirect_request", cs "do_open", cs "proxy_open"] then none
  else
    let i := findChr 95 meth
    if i < 1 then none
    else
      let protocol := meth.take i.toNat
      let condition := meth.drop (i + 1).toNat
      if (cs "error").isPrefixOf condition then
        let j := findChr 95 condition + i + 1
        let kind := meth.drop (j + 1).toNat
        some (.error protocol (match int kind with | some n => .inl n | none => .inr kind))
      else if condition = cs "open" then some (.openP protocol)
      else if condition = cs "response" then some (.response protocol)
      else if condition = cs "request" then some (.request protocol)
      else none

variable {H : Type}
/-- `bisect.insort` on a sorted list, or `append` on an empty one: after all that are not greater -/
def insort (lt : H → H → Bool) (h : H) : List H → List H
  | [] => [h]
  | x :: l => if lt h x then h :: x :: l else x :: insort lt h l
structure Od (H : Type) where
  handlers : List H
  filed : List (Place × List H)
/-- `meths` is `dir(handler)`; the last part is whether `handler.add_parent(self)` is called. -/
def addHandler (int : T → Option Int) (lt : H → H → Bool) (o : Od H) (h : H) (meths : List T) : Od H × Bool :=
  let (filed, added) := meths.foldl (fun (st : List (Place × List H) × Bool) meth =>
    match place int meth with
    | none => st
    | some p => (dset st.1 p (insort lt h ((dget st.1 p).getD [])), true)) (o.filed, false)
  if added then ({ handlers := insort lt h o.handlers, filed := filed }, true) else ({ o with filed := filed }, false)

/-- The method `meth` belongs to the place: `<p>_open`, `<p>_response`, `<p>_request`, or `<p>_error` with
what follows its underscore for the kind (`error` and what follows it, if there is no underscore), a
number if `int` takes it. `p` is not empty and has no underscore; three methods of the handlers here are
no such methods. -/
def Names (int : T → Option Int) (meth : T) (pl : Place) : Prop :=
  meth ≠ cs "redirect_request" ∧ meth ≠ cs "do_open" ∧ meth ≠ cs "proxy_open" ∧
  ∃ p c, meth = p ++ 95 :: c ∧ p ≠ [] ∧ 95 ∉ p ∧
    ((c = cs "open" ∧ pl = .openP p) ∨ (c = cs "response" ∧ pl = .response p) ∨ (c = cs "request" ∧ pl = .request p) ∨
      ∃ e k, c = cs "error" ++ e ∧ ((95 ∉ e ∧ k = c) ∨ ∃ e', e = e' ++ 95 :: k ∧ 95 ∉ e') ∧
        pl = .error p (match int k with | some n => .inl n | none => .inr k))
/-- `l'` is `l` with `h` put in `n` times, each time before the first that is greater. -/
inductive Put (lt : H → H → Bool) (h : H) : Nat → List H → List H → Prop
  | zero {l} : Put lt h 0 l l
  | succ {n a b l} : (∀ x ∈ a, lt h x = false) → (∀ x, b.head? = some x → lt h x = true) → Put lt h n (a ++ h :: b) l → Put lt h (n + 1) (a ++ b) l

/-- **`add_handler(handler)`**: the handler is put into each place that one of its methods names, once for
each such method, after those that are not greater; and once into `handlers`, with a call of
`add_parent`, exactly if there is such a method. Nothing else changes. -/
def AddHandlerSpec (F : (T → Option Int) → (H → H → Bool) → Od H → H → List T → Od H × Bool) : Prop := ∀ int lt o h meths,
  ((F int lt o h meths).2 = true ↔ ∃ m ∈ meths, ∃ pl, Names int m pl) ∧
  Put lt h (if (F int lt o h meths).2 then 1 else 0) o.handlers (F int lt o h meths).1.handlers ∧
  ∀ pl n, (∃ hit : List T, hit.Sublist meths ∧ hit.length = n ∧ (∀ m, (Names int m pl → hit.count m = meths.count m) ∧ (¬Names int m pl → m ∉ hit))) →
    Put lt h n ((dget o.filed pl).getD []) ((dget (F int lt o h meths).1.filed pl).getD [])

theorem insort_put (lt : H → H → Bool) (h : H) : ∀ l, ∃ a b, l = a ++ b ∧ insort lt h l = a ++ h :: b ∧ (∀ x ∈ a, lt h x = false) ∧ ∀ x, b.head? = some x → lt h x = true
  | [] => ⟨[], [], rfl, rfl, by simp, by simp⟩
  | x :: l => by
    obtain ⟨a, b, h1, h2, h3, h4⟩ := insort_put lt h l
    by_cases hx : lt h x = true
    · exact ⟨[], x :: l, rfl, by simp [insort, hx], by simp, by simpa using hx⟩
    · exact ⟨x :: a, b, by simp [h1], by simp [insort, hx, h2], by simpa [hx] using h3, h4⟩

theorem put_insort {lt : H → H → Bool} {h : H} {n : Nat} {l l' : List H} (hp : Put lt h n (insort lt h l) l') : Put lt h (n + 1) l l' := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := insort_put lt h l
  rw [h2] at hp; rw [h1]; exact .succ h3 h4 hp

theorem put_one {lt : H → H → Bool} {h : H} {l l' : List H} (hp : Put lt h 1 l l') :
    ∃ a b, l = a ++ b ∧ l' = a ++ h :: b ∧ (∀ x ∈ a, lt h x = false) ∧ ∀ x, b.head? = some x → lt h x = true := by
  generalize hn : 1 = n at hp
  cases hp with
  | zero => cases hn
  | @succ n a b l h1 h2 h3 =>
    obtain rfl : n = 0 := by omega
    generalize hm : a ++ h :: b = z at h3
    generalize h0 : 0 = k at h3
    cases h3 with
    | zero => exact ⟨a, b, rfl, hm.symm, h1, h2⟩
    | succ => cases h0

theorem findChr_at {c : Nat} {a b : T} (h : c ∉ a) : findChr c (a ++ c :: b) = a.length := by
  unfold findChr
  rw [if_pos (by simp), (Wo.dropW_split (· ≠ c) a (c :: b) (fun d hd => by simp; rintro rfl; exact h hd) (by simp)).2]
theorem findChr_no {c : Nat} {t : T} (h : c ∉ t) : findChr c t = -1 := if_neg h

/-- `error` has no underscore. -/
theorem err_no : (95 : Nat) ∉ cs "error" := by decide

theorem place_at (int : T → Option Int) {p c : T} (h1 : p ≠ []) (h2 : 95 ∉ p) (hx : p ++ 95 :: c ∉ [cs "redirect_request", cs "do_open", cs "proxy_open"]) :
    place int (p ++ 95 :: c) = if (cs "error").isPrefixOf c then
        let kind := if 95 ∈ c then (c.dropWhile (· ≠ 95)).tail else c
        some (.error p (match int kind with | some n => .inl n | none => .inr kind))
      else if c = cs "open" then some (.openP p) else if c = cs "response" then some (.response p) else if c = cs "request" then some (.request p) else none := by
  have hl : 0 < p.length := List.length_pos_iff.2 h1
  unfold place
  rw [if_neg hx]
  simp only [findChr_at h2]
  rw [if_neg (by omega)]
  have e1 : (p ++ 95 :: c).take ((p.length : Int)).toNat = p := by simp
  have e2 : (p ++ 95 :: c).drop ((p.length : Int) + 1).toNat = c := by
    rw [show ((p.length : Int) + 1).toNat = p.length + 1 by omega, List.drop_append]; simp
  rw [e1, e2]
  have e3 : (p ++ 95 :: c).drop (findChr 95 c + p.length + 1 + 1).toNat = if 95 ∈ c then (c.dropWhile (· ≠ 95)).tail else c := by
    by_cases h : 95 ∈ c
    · obtain ⟨a, b, rfl, ha⟩ := List.eq_append_cons_of_mem h
      rw [findChr_at ha, if_pos h, (Wo.dropW_split (· ≠ 95) a (95 :: b) (fun d hd => by simp; rintro rfl; exact ha hd) (by simp)).1]
      rw [show ((a.length : Int) + p.length + 1 + 1).toNat = p.length + (1 + (a.length + 1)) by omega, ← List.drop_drop, List.drop_left, ← List.drop_drop]
      simp
    · rw [findChr_no h, if_neg h, show ((-1 : Int) + p.length + 1 + 1).toNat = p.length + 1 by omega, ← List.drop_drop, List.drop_left]; rfl
  simp only [e3]

theorem place_iff (int : T → Option Int) (meth : T) (pl : Place) : place int meth = some pl ↔ Names int meth pl := by
  constructor
  · intro h
    by_cases hx : meth ∈ [cs "redirect_request", cs "do_open", cs "proxy_open"]
    · unfold place at h; rw [if_pos hx] at h; cases h
    · have hx' := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx'
      refine ⟨hx'.1, hx'.2.1, hx'.2.2, ?_⟩
      by_cases hu : 95 ∈ meth
      · obtain ⟨p, c, rfl, h2⟩ := List.eq_append_cons_of_mem hu
        by_cases h1 : p = []
        · subst h1; unfold place at h; rw [if_neg hx] at h; rw [show findChr 95 ([] ++ 95 :: c) = 0 from findChr_at (a := []) (by simp)] at h; simp at h
        · refine ⟨p, c, rfl, h1, h2, ?_⟩
          rw [place_at int h1 h2 hx] at h
          split at h
          · rename_i h3
            obtain ⟨e, rfl⟩ := List.isPrefixOf_iff_prefix.1 h3
            injection h with h
            refine .inr (.inr (.inr ⟨e, _, rfl, ?_, h.symm⟩))
            by_cases h4 : 95 ∈ e
            · obtain ⟨e', k, rfl, h5⟩ := List.eq_append_cons_of_mem h4
              refine .inr ⟨e', ?_, h5⟩
              have : cs "error" ++ (e' ++ 95 :: k) = (cs "error" ++ e') ++ 95 :: k := by simp
              rw [if_pos (by simp), this, (Wo.dropW_split (· ≠ 95) (cs "error" ++ e') (95 :: k) (fun d hd => by
                simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
                rintro rfl; rcases List.mem_append.1 hd with hd | hd
                · exact err_no hd
                · exact h5 hd) (by simp)).1]; rfl
            · exact .inl ⟨h4, by rw [if_neg]; intro h5; rcases List.mem_append.1 h5 with h5 | h5; exact err_no h5; exact h4 h5⟩
          · split at h
            · rename_i h3; injection h with h; exact .inl ⟨h3, h.symm⟩
            · split at h
              · rename_i h3; injection h with h; exact .inr (.inl ⟨h3, h.symm⟩)
              · split at h
                · rename_i h3; injection h with h; exact .inr (.inr (.inl ⟨h3, h.symm⟩))
                · cases h
      · unfold place at h; rw [if_neg hx, findChr_no hu] at h; simp at h
  · rintro ⟨x1, x2, x3, p, c, rfl, h1, h2, h3⟩
    rw [place_at int h1 h2 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨x1, x2, x3⟩)]
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e, k, rfl, h3, rfl⟩
    · rfl
    · rfl
    · rfl
    · rw [if_pos (List.isPrefixOf_iff_prefix.2 ⟨e, rfl⟩)]
      have : (if 95 ∈ cs "error" ++ e then ((cs "error" ++ e).dropWhile (· ≠ 95)).tail else cs "error" ++ e) = k := by
        rcases h3 with ⟨h3, rfl⟩ | ⟨e', rfl, h5⟩
        · rw [if_neg]; intro h5; rcases List.mem_append.1 h5 with h5 | h5
          · exact err_no h5
          · exact h3 h5
        · have : cs "error" ++ (e' ++ 95 :: k) = (cs "error" ++ e') ++ 95 :: k := by simp
          rw [if_pos (by simp), this, (Wo.dropW_split (· ≠ 95) (cs "error" ++ e') (95 :: k) (fun d hd => by
            simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
            rintro rfl; rcases List.mem_append.1 hd with hd | hd
            · exact err_no hd
            · exact h5 hd) (by simp)).1]; rfl
      simp only [this]

theorem fold_places (int : T → Option Int) (lt : H → H → Bool) (h : H) (pl : Place) : ∀ (meths : List T) (st : List (Place × List H) × Bool),
    let r := meths.foldl (fun (st : List (Place × List H) × Bool) meth =>
      match place int meth with | none => st | some p => (dset st.1 p (insort lt h ((dget st.1 p).getD [])), true)) st
    (r.2 = true ↔ st.2 = true ∨ ∃ m ∈ meths, ∃ p, Names int m p) ∧
    Put lt h (meths.countP fun m => place int m == some pl) ((dget st.1 pl).getD []) ((dget r.1 pl).getD [])
  | [], st => ⟨by simp, .zero⟩
  | m :: ms, st => by
    simp only [List.foldl_cons]
    cases hm : place int m with
    | none =>
      have ih := fold_places int lt h pl ms st
      have hn : ¬∃ p, Names int m p := fun ⟨p, hp⟩ => by rw [(place_iff int m p).2 hp] at hm; cases hm
      refine ⟨by rw [ih.1]; simp only [List.mem_cons, exists_eq_or_imp, hn, false_or], ?_⟩
      rw [List.countP_cons, hm]; simpa using ih.2
    | some p =>
      have ih := fold_places int lt h pl ms (dset st.1 p (insort lt h ((dget st.1 p).getD [])), true)
      have hn : ∃ p, Names int m p := ⟨p, (place_iff int m p).1 hm⟩
      refine ⟨by rw [ih.1]; simp only [List.mem_cons, exists_eq_or_imp, hn, true_or, or_true], ?_⟩
      have ih2 := ih.2
      rw [List.countP_cons, hm]
      by_cases e : p = pl
      · subst e
        simp only [beq_self_eq_true, if_true]
        rw [dget_dset, if_pos rfl, Option.getD_some] at ih2
        exact put_insort ih2
      · have : (some p == some pl) = false := by simpa using e
        rw [dget_dset, if_neg e] at ih2
        simpa only [this, Bool.false_eq_true, if_false, Nat.add_zero] using ih2

theorem addHandler_spec : AddHandlerSpec (H := H) addHandler := by
  intro int lt o h meths
  have f := fun pl => fold_places int lt h pl meths (o.filed, false)
  have f1 := (f (.openP [])).1
  simp only [Bool.false_eq_true, false_or] at f1
  have e2 : (addHandler int lt o h meths).2 = (meths.foldl (fun (st : List (Place × List H) × Bool) meth =>
      match place int meth with | none => st | some p => (dset st.1 p (insort lt h ((dget st.1 p).getD [])), true)) (o.filed, false)).2 := by
    unfold addHandler; dsimp only; split <;> simp_all
  have e1 : (addHandler int lt o h meths).1.filed = (meths.foldl (fun (st : List (Place × List H) × Bool) meth =>
      match place int meth with | none => st | some p => (dset st.1 p (insort lt h ((dget st.1 p).getD [])), true)) (o.filed, false)).1 := by
    unfold addHandler; dsimp only; split <;> rfl
  refine ⟨by rw [e2]; exact f1, ?_, fun pl n hn => ?_⟩
  · unfold addHandler; dsimp only; split
    · simp only [if_true]
      exact put_insort .zero
    · simp only [Bool.false_eq_true, if_false]; exact .zero
  · obtain ⟨hit, h1, rfl, h3⟩ := hn
    have : hit.length = meths.countP fun m => place int m == some pl := by
      have hp : hit.Perm (meths.filter fun m => place int m == some pl) := by
        rw [List.perm_iff_count]; intro m
        by_cases hN : Names int m pl
        · rw [(h3 m).1 hN, List.count_filter (by simpa using (place_iff int m pl).2 hN)]
        · rw [List.count_eq_zero.2 ((h3 m).2 hN)]; symm; rw [List.count_eq_zero, List.mem_filter]; rintro ⟨_, h4⟩; exact hN ((place_iff int m pl).1 (by simpa using h4))
      rw [hp.length_eq, List.countP_eq_length_filter]
    rw [this, e1]; exact (f pl).2

end PyLean.CoreLibs.ValMod.Uq
