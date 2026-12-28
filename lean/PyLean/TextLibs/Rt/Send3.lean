import PyLean.TextLibs.Rt.Send2

/-! `HTTPHandler.emit` on actual values: the request that it sends -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- The outside: `form` is `urllib.parse.urlencode` of the dict of the attributes of the record, or what it raises, and `bad` says which calls raise -/
structure HttpW where
  form : V → Except V T
  bad : String → List V → Option V
/-- `t.find(c)` for one character -/
def findC (c : Nat) (t : T) : Int := match t.findIdx? (· == c) with | some i => i | none => -1
def httpT (w : HttpW) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "import urllib.parse", [] => some (pure .none)
  | "import http.client", [] => some (pure .none)
  | "import base64", [] => some (pure .none)
  | "http.client.HTTPSConnection(_, context=_)", l => some (out w.bad "HTTPSConnection" l (.name "connection"))
  | "http.client.HTTPConnection(_)", l => some (out w.bad "HTTPConnection" l (.name "connection"))
  | "_.mapLogRecord(_)", [k, r] => some (Lh.mapRecord W0 (k, r))
  | "urllib.parse.urlencode(_)", [d] => some (match w.form d with | .ok t => pure (.str t) | .error e => raise e)
  | "_ % _", [.str [37, 99, 37, 115], .tup [.str [c], .str d]] => some (pure (.str (c :: d)))
  | "_.putrequest(_, _)", [_, m, u] => some (out w.bad "putrequest" [m, u] .none)
  | "_.putheader(_, _)", [_, m, u] => some (out w.bad "putheader" [m, u] .none)
  | "_.endheaders()", [_] => some (out w.bad "endheaders" [] .none)
  | "_.send(_)", [_, x] => some (out w.bad "send" [x] .none)
  | "_.getresponse()", [_] => some (out w.bad "getresponse" [] .none)
  | "_.handleError(_)", [_, r] => some (out w.bad "handleError" [r] .none)
  | "str(_)", [.int n] => some (pure (.str (dec n)))
  | "_.encode(_)", [.str t, .str _] => some (match enc8 t with | some b => pure (.byt b) | none => raise (.exc "UnicodeEncodeError" []))
  | "base64.b64encode(_)", [.byt b] => some (pure (.byt (enc64 b)))
  | "_.strip()", [.byt b] => some (pure (.byt ((b.dropWhile isW).reverse.dropWhile isW).reverse))
  | "_.decode(_)", [.byt b, .str _] => some (if b.all (· < 128) = true then pure (.str b) else unmodelled)
  | _, _ => none
where isW (c : Nat) : Bool := c == 32 || (decide (9 ≤ c) && decide (c ≤ 13))
rtable httpT
def httpN (n : String) (a : List V) : Mv Int := match n, a with
  | "len(_)", [.str t] => pure t.length
  | "_.find(_)", [.str t, .str [c]] => pure (findC c t)
  | _, _ => unmodelled
rtable httpN
def connT (w : HttpW) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_.getConnection(_, _)", [k, h, s] => some (Lh.getConnection (vW (httpT w) cmps) (k, h, s))
  | _, _ => none
rtable connT
abbrev Whttp (w : HttpW) : World St V := vX (also (connT w) (also (httpT w) base)) cmps [] httpN attrV
/-- `emit(record)`: a connection to the host, by HTTPS with the context for a true `secure`. Then one request with the method. For GET the url has the form behind it, after `&` if there is a `?` in the url and else after `?`; there is no body. For POST the url is as it is; the headers tell the type of a form and the number of the bytes of the body, which are the form itself. For credentials (user, password) there is the header Authorization with `Basic ` and a text that is the UTF-8 bytes of `user:password` in base64. Then the answer is asked for. The form is any ASCII text, as urlencode gives. An exception of urlencode comes when there is only the connection. The first exception ends the calls: an Exception goes to `handleError` with the record, another one goes on. No attribute of another object changes. -/
def HttpLaw (f : HttpW → V × V → Mv Unit) : Prop := ∀ (w : HttpW) (s : St) (k r : Nat) (host url : T) (get : Bool) (secure context dict : V) (login : Option (T × T)) (l : List V),
  let at_ := s.heap k
  s.heap 7 "log" = some (.lst l) → at_ "host" = some (.str host) → at_ "url" = some (.str url) → at_ "method" = some (.str (if get = true then cs "GET" else cs "POST")) → at_ "secure" = some secure → at_ "context" = some context → s.heap r "__dict__" = some dict →
  at_ "credentials" = some ((login.map fun p => V.tup [.str p.1, .str p.2]).getD .none) → (∀ j, secure ≠ .obj j) → (∀ p ∈ login, ∀ c ∈ p.1 ++ p.2, c < 1114112 ∧ ¬(55296 ≤ c ∧ c ≤ 57343)) → (∀ t, w.form dict = .ok t → ∀ c ∈ t, c < 128) → (∀ x, w.bad "handleError" x = none) →
  let done := f w (.obj k, .obj r) s
  let connect := if truthV secure = true then ("HTTPSConnection", [.str host, context]) else ("HTTPConnection", [.str host])
  let header (a b : T) : String × List V := ("putheader", [.str a, .str b])
  (match w.form dict with
    | .error e => Emits w.bad (some e) [connect] (.obj r) l done
    | .ok t => ∃ auth : List (String × List V), (match login with | none => auth = [] | some (u, p) => ∃ b x, Is8 (u ++ 58 :: p) b ∧ Is64 b x ∧ auth = [header (cs "Authorization") (cs "Basic " ++ x)]) ∧
      Emits w.bad none (if get = true then connect :: ("putrequest", [.str (cs "GET"), .str (url ++ (if 63 ∈ url then 38 else 63) :: t)]) :: auth ++ [("endheaders", []), ("getresponse", [])]
        else connect :: ("putrequest", [.str (cs "POST"), .str url]) :: header (cs "Content-type") (cs "application/x-www-form-urlencoded") :: header (cs "Content-length") (dec t.length) :: auth ++ [("endheaders", []), ("send", [.byt t]), ("getresponse", [])]) (.obj r) l done) ∧
  ∀ j a, ¬(j = 7 ∧ a = "log") → j ≠ 8 → done.2.heap j a = s.heap j a
def HttpReal : Prop := HttpLaw fun w => Lh.httpEmit (Whttp w)
theorem findC_in (c : Nat) (t : T) : (0 ≤ findC c t) = (c ∈ t) := by
  unfold findC
  rcases h : t.findIdx? (· == c) with _ | i
  · rw [List.findIdx?_eq_none_iff] at h
    simp only [eq_iff_iff]; refine ⟨fun h => by simp at h, fun m => ?_⟩; have := h c m; simp at this
  · have := (List.findIdx?_eq_some_iff_getElem.1 h)
    obtain ⟨a, b, _⟩ := this
    simp only [eq_iff_iff]; exact ⟨fun _ => by simp at b; rw [← b]; exact List.getElem_mem _, fun _ => Int.natCast_nonneg _⟩
theorem ch64_ok : ∀ n < 64, ch64 n < 128 ∧ httpT.isW (ch64 n) = false := by decide
theorem enc64_ok : ∀ (b : List Nat), (∀ x ∈ b, x < 256) → ∀ c ∈ enc64 b, c < 128 ∧ httpT.isW c = false
  | [], _ => by simp [enc64]
  | [a], h => by
    have := h a (by simp)
    simp only [enc64, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ch64_ok _ (by omega), ch64_ok _ (by omega), by decide, by decide⟩
  | [a, b], h => by
    have := h a (by simp); have := h b (by simp)
    simp only [enc64, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ch64_ok _ (by omega), ch64_ok _ (by omega), ch64_ok _ (by omega), by decide⟩
  | a :: b :: c :: r, h => by
    have := h a (by simp); have := h b (by simp); have := h c (by simp)
    simp only [enc64, List.mem_cons, forall_eq_or_imp]
    exact ⟨ch64_ok _ (by omega), ch64_ok _ (by omega), ch64_ok _ (by omega), ch64_ok _ (by omega), enc64_ok r fun x hx => h x (by simp [hx])⟩
theorem no_strip (b : List Nat) (h : ∀ c ∈ b, httpT.isW c = false) : ((b.dropWhile httpT.isW).reverse.dropWhile httpT.isW).reverse = b := by
  have d : ∀ l : List Nat, (∀ c ∈ l, httpT.isW c = false) → l.dropWhile httpT.isW = l := by
    intro l h; cases l with
    | nil => rfl
    | cons c l => rw [List.dropWhile_cons, h c (by simp)]; rfl
  rw [d b h, d _ (by simpa using h), List.reverse_reverse]
theorem is8_bytes {t b} (h : Is8 t b) : ∀ x ∈ b, x < 256 := by
  induction h with
  | nil => simp
  | one h _ ih => simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨by omega, ih⟩
  | two h1 h2 h3 _ ih => simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨by omega, by omega, ih⟩
  | three h1 h2 h3 _ _ _ ih => simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨by omega, by omega, by omega, ih⟩
  | four h1 h2 h3 _ _ _ ih => simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨by omega, by omega, by omega, by omega, ih⟩
/-- What the header of the credentials is made of -/
theorem auth_text (u p : T) (h : ∀ c ∈ u ++ p, c < 1114112 ∧ ¬(55296 ≤ c ∧ c ≤ 57343)) : ∃ b, enc8 (u ++ 58 :: p) = some b ∧ Is8 (u ++ 58 :: p) b ∧ Is64 b (enc64 b) ∧ (enc64 b).all (· < 128) = true ∧ (((enc64 b).dropWhile httpT.isW).reverse.dropWhile httpT.isW).reverse = enc64 b := by
  have h' : ∀ c ∈ u ++ 58 :: p, c < 1114112 ∧ ¬(55296 ≤ c ∧ c ≤ 57343) := by
    intro c hc; simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with a | rfl | a
    · exact h c (by simp [a])
    · decide
    · exact h c (by simp [a])
  rcases e : enc8 (u ++ 58 :: p) with _ | b
  · obtain ⟨c, m, q⟩ := (enc8_none _).1 e; exact absurd q (h' c m).2
  · have i := enc8_is _ _ (fun c m => (h' c m).1) e
    have o := enc64_ok b (is8_bytes i)
    exact ⟨b, rfl, i, enc64_is b (is8_bytes i), by rw [List.all_eq_true]; intro c m; simpa using (o c m).1, no_strip _ fun c m => (o c m).2⟩
/-- The part of `httpHeaders` about the credentials -/
def credM (w : HttpW) (k : Nat) : Mv Unit := (do
  if (← (Whttp w).truth (← (Whttp w).attr "credentials" (.obj k))) = true then
    do_ (Whttp w) "import base64" []
    let t ← fmt (Whttp w) "%s:%s" (← (Whttp w).attr "credentials" (.obj k))
    let t ← (Whttp w).call "base64.b64encode(_)" [← (Whttp w).call "_.encode(_)" [t, (Whttp w).s "utf-8"]]
    let t ← (Whttp w).call "_.decode(_)" [← (Whttp w).call "_.strip()" [t], (Whttp w).s "ascii"]
    do_ (Whttp w) "_.putheader(_, _)" [.name "connection", (Whttp w).s "Authorization", ← (Whttp w).call "_ + _" [(Whttp w).s "Basic ", t]] : Mv Unit)
theorem fmt_none (w : HttpW) (u p : T) : httpT w "_ % _" [.str (cs "%s:%s"), .tup [.str u, .str p]] = none := rfl
theorem fmt_some (w : HttpW) (c : Nat) (d : T) : httpT w "_ % _" [.str (cs "%c%s"), .tup [.str [c], .str d]] = some (pure (.str (c :: d))) := rfl
theorem tail_ran (w : HttpW) (s : St) (k : Nat) (login : Option (T × T)) (l : List V) (rest : List (String × List V)) (g : Unit → Mv Unit) (b : List Nat) (hl : s.heap 7 "log" = some (.lst l)) (h1 : s.heap k "credentials" = some ((login.map fun p => V.tup [.str p.1, .str p.2]).getD .none))
    (hb : ∀ p ∈ login, enc8 (p.1 ++ 58 :: p.2) = some b ∧ (enc64 b).all (· < 128) = true ∧ (((enc64 b).dropWhile httpT.isW).reverse.dropWhile httpT.isW).reverse = enc64 b)
    (hg : ∀ s' l', s'.heap 7 "log" = some (.lst l') → (∀ a, a ≠ "log" → ∀ j, s'.heap j a = s.heap j a) → Ran w.bad none rest (g ()) s' l') :
    Ran w.bad none ((if login.isSome = true then [("putheader", [V.str (cs "Authorization"), V.str (cs "Basic " ++ enc64 b)])] else []) ++ rest) (credM w k >>= g) s l := by
  cases login with
  | none => refine ran_eq (hg s l hl fun _ _ _ => rfl) ?_; unfold credM; vrun [h1, Option.map_none]
  | some p =>
    obtain ⟨u, p⟩ := p
    obtain ⟨e1, e2, e3⟩ := hb _ rfl
    dsimp only at e1
    refine ran_eq (m' := out w.bad "putheader" [.str (cs "Authorization"), .str (cs "Basic " ++ enc64 b)] .none >>= fun _ => g ()) (ran_out hl fun _ => hg _ _ (noted_log hl _) fun a ha j => noted_get _ _ _ _ ha) ?_
    have pc : pct (cs "%s:%s") [.str u, .str p] = some (u ++ 58 :: p) := by simp [pct, cs, strV]
    unfold credM; vrun [h1, Option.map_some, List.isEmpty_cons, fmt, fmt_none, pctM, pc, e1, e3, e2]
    rcases w.bad "putheader" _ with _ | e <;> vrun []
theorem get_ne : (cs "GET" == cs "POST") = false := rfl
theorem post_ne : (cs "POST" == cs "GET") = false := rfl
/-- What is after the headers -/
def restM (w : HttpW) (k : Nat) (data : V) : Mv Unit := do
  do_ (Whttp w) "_.endheaders()" [.name "connection"]
  if (← Lh.methodIs (Whttp w) (.obj k) "POST") = true then do_ (Whttp w) "_.send(_)" [.name "connection", ← (Whttp w).call "_.encode(_)" [data, (Whttp w).s "utf-8"]]
  do_ (Whttp w) "_.getresponse()" [.name "connection"]
theorem rest_get (w : HttpW) (s : St) (k : Nat) (t : T) (l : List V) (hl : s.heap 7 "log" = some (.lst l)) (h3 : s.heap k "method" = some (.str (cs "GET"))) : Ran w.bad none [("endheaders", []), ("getresponse", [])] (restM w k (.str t)) s l := by
  refine ran_eq (m' := out w.bad "endheaders" [] .none >>= fun _ => out w.bad "getresponse" [] .none >>= fun _ => pure ()) (ran_out hl fun _ => ran_out (noted_log hl _) fun _ => ran_done (noted_log (noted_log hl _) _)) ?_
  unfold restM Lh.methodIs; vrun []
  rcases w.bad "endheaders" [] with _ | e <;> vrun [h3, get_ne]
theorem rest_post (w : HttpW) (s : St) (k : Nat) (t : T) (l : List V) (e8 : enc8 t = some t) (hl : s.heap 7 "log" = some (.lst l)) (h3 : s.heap k "method" = some (.str (cs "POST"))) : Ran w.bad none [("endheaders", []), ("send", [.byt t]), ("getresponse", [])] (restM w k (.str t)) s l := by
  refine ran_eq (m' := out w.bad "endheaders" [] .none >>= fun _ => out w.bad "send" [.byt t] .none >>= fun _ => out w.bad "getresponse" [] .none >>= fun _ => pure ()) (ran_out hl fun _ => ran_out (noted_log hl _) fun _ => ran_out (noted_log (noted_log hl _) _) fun _ => ran_done (noted_log (noted_log (noted_log hl _) _) _)) ?_
  unfold restM Lh.methodIs; vrun []
  rcases w.bad "endheaders" [] with _ | e <;> vrun [h3, beq_self_eq_true, e8]
  rcases w.bad "send" _ with _ | e <;> vrun []
theorem heads_get (w : HttpW) (s : St) (k : Nat) (d : V) (h3 : s.heap k "method" = some (.str (cs "GET"))) : Lh.httpHeaders (Whttp w) (.obj k) (.name "connection") d s = credM w k s := by
  unfold Lh.httpHeaders credM Lh.methodIs; vrun [h3, get_ne]
theorem heads_post (w : HttpW) (s : St) (k : Nat) (t : T) (h3 : s.heap k "method" = some (.str (cs "POST"))) : Lh.httpHeaders (Whttp w) (.obj k) (.name "connection") (.str t) s =
    (out w.bad "putheader" [.str (cs "Content-type"), .str (cs "application/x-www-form-urlencoded")] .none >>= fun _ => out w.bad "putheader" [.str (cs "Content-length"), .str (dec t.length)] .none >>= fun _ => credM w k) s := by
  unfold Lh.httpHeaders credM Lh.methodIs; vrun [h3, beq_self_eq_true]
  rcases w.bad "putheader" [.str (cs "Content-type"), .str (cs "application/x-www-form-urlencoded")] with _ | e <;> vrun []
  rcases w.bad "putheader" [.str (cs "Content-length"), .str (dec t.length)] with _ | e <;> vrun []
theorem httpReal_proven : HttpReal := by
  intro w s k r host url get secure context dict login l
  dsimp only
  intro hl h1 h2 h3 h4 h5 h6 h7 n1 hu ha hb
  have ts : truthM secure s = (.ok (truthV secure), s) := truthM_plain n1 s
  have cn : Lh.getConnection (vW (httpT w) cmps) (.obj k, .str host, secure) s = (out w.bad (if truthV secure = true then ("HTTPSConnection", [V.str host, context]) else ("HTTPConnection", [.str host])).1 (if truthV secure = true then ("HTTPSConnection", [V.str host, context]) else ("HTTPConnection", [.str host])).2 (.name "connection")) s := by
    unfold Lh.getConnection; cases c : truthV secure <;> vrun [ts, c, h5]
  generalize hc : (if truthV secure = true then ("HTTPSConnection", [V.str host, context]) else ("HTTPConnection", [.str host])) = conn at cn ⊢
  have fin_ : ∀ {last calls} (_ : Ran w.bad last calls (Lh.httpSend (Whttp w) (.obj k) (.obj r)) s l), Emits w.bad last calls (.obj r) l (Lh.httpEmit (Whttp w) (.obj k, .obj r) s) ∧ ∀ j a, ¬(j = 7 ∧ a = "log") → j ≠ 8 → (Lh.httpEmit (Whttp w) (.obj k, .obj r) s).2.heap j a = s.heap j a := by
    rintro last calls ⟨s', a1, a2, a3⟩
    refine ⟨ends_out hb rfl (fun _ _ => rfl) a1 a2, fun j a c d => ?_⟩
    show (tryX _ _ s).2.heap j a = _
    unfold tryX; rw [a1]
    split
    · rename_i x y z e1; cases h : (callsOf _ _ _).2 <;> rw [h] at e1 <;> simp at e1
      obtain ⟨rfl, rfl⟩ := e1
      unfold on; split
      · rename_i q; split at q <;> simp at q; subst q; vrun [hb]; rw [noted_other _ _ _ _ c]; exact a3 j a c d
      · exact a3 j a c d
    · exact a3 j a c d
  rcases ht : w.form dict with e | t
  · refine fin_ (ran_eq (m' := out w.bad conn.1 conn.2 (.name "connection") >>= fun _ => raise e) (ran_out hl fun _ => ⟨_, rfl, by simpa [callsOf] using noted_log hl _, fun _ _ _ _ => rfl⟩) ?_)
    unfold Lh.httpSend; vrun [h1, h4, h2, cn]
    rcases w.bad conn.1 conn.2 with _ | e' <;> vrun [h2, Lh.mapRecord, h6, ht]
  · dsimp only
    have e8 : enc8 t = some t := enc8_low t (ha t ht)
    have main : ∀ b, (∀ p ∈ login, enc8 (p.1 ++ 58 :: p.2) = some b ∧ (enc64 b).all (· < 128) = true ∧ (((enc64 b).dropWhile httpT.isW).reverse.dropWhile httpT.isW).reverse = enc64 b) →
        Ran w.bad none (if get = true then conn :: ("putrequest", [.str (cs "GET"), .str (url ++ (if 63 ∈ url then 38 else 63) :: t)]) :: (if login.isSome = true then [("putheader", [V.str (cs "Authorization"), V.str (cs "Basic " ++ enc64 b)])] else []) ++ [("endheaders", []), ("getresponse", [])]
          else conn :: ("putrequest", [.str (cs "POST"), .str url]) :: ("putheader", [.str (cs "Content-type"), .str (cs "application/x-www-form-urlencoded")]) :: ("putheader", [.str (cs "Content-length"), .str (dec t.length)]) :: (if login.isSome = true then [("putheader", [V.str (cs "Authorization"), V.str (cs "Basic " ++ enc64 b)])] else []) ++
            [("endheaders", []), ("send", [.byt t]), ("getresponse", [])]) (Lh.httpSend (Whttp w) (.obj k) (.obj r)) s l := by
      intro b hbb
      cases get with
      | true =>
        simp only [if_true] at h3 ⊢
        refine ran_eq (m' := out w.bad conn.1 conn.2 (.name "connection") >>= fun _ => out w.bad "putrequest" [.str (cs "GET"), .str (url ++ (if 63 ∈ url then 38 else 63) :: t)] .none >>= fun _ => credM w k >>= fun _ => restM w k (.str t)) ?_ ?_
        · exact ran_out hl fun _ => ran_out (noted_log hl _) fun _ => tail_ran w _ k login _ _ _ b (noted_log (noted_log hl _) _) (by vrun [h7]) hbb fun s' l' a c => rest_get w s' k t l' a (by rw [c "method" (by decide)]; vrun [h3])
        · unfold Lh.httpSend Lh.httpUrl Lh.methodIs; vrun [h1, h4, h2, cn]
          rcases w.bad conn.1 conn.2 with _ | e' <;> vrun [h2, h3, Lh.mapRecord, h6, ht, beq_self_eq_true, findC_in, show cs "?" = [63] from rfl]
          by_cases q : 63 ∈ url <;> simp only [q, if_true, if_false] <;> vrun [h2, h3, fmt_some, show cs "&" = [38] from rfl] <;> rcases w.bad "putrequest" _ with _ | e' <;> vrun [show cs ":" = [58] from rfl] <;> simp only [ite_self] <;> rw [heads_get w _ k _ (by vrun [h3])] <;> unfold restM Lh.methodIs <;> vrun []
      | false =>
        simp only [Bool.false_eq_true, if_false] at h3 ⊢
        refine ran_eq (m' := out w.bad conn.1 conn.2 (.name "connection") >>= fun _ => out w.bad "putrequest" [.str (cs "POST"), .str url] .none >>= fun _ =>
          (out w.bad "putheader" [.str (cs "Content-type"), .str (cs "application/x-www-form-urlencoded")] .none >>= fun _ => out w.bad "putheader" [.str (cs "Content-length"), .str (dec t.length)] .none >>= fun _ => credM w k >>= fun _ => restM w k (.str t))) ?_ ?_
        · exact ran_out hl fun _ => ran_out (noted_log hl _) fun _ => ran_out (noted_log (noted_log hl _) _) fun _ => ran_out (noted_log (noted_log (noted_log hl _) _) _) fun _ =>
            tail_ran w _ k login _ _ _ b (noted_log (noted_log (noted_log (noted_log hl _) _) _) _) (by vrun [h7]) hbb fun s' l' a c => rest_post w s' k t l' e8 a (by rw [c "method" (by decide)]; vrun [h3])
        · unfold Lh.httpSend Lh.httpUrl Lh.methodIs; vrun [h1, h4, h2, cn]
          rcases w.bad conn.1 conn.2 with _ | e' <;> vrun [h2, h3, Lh.mapRecord, h6, ht, post_ne]
          rcases w.bad "putrequest" _ with _ | e' <;> vrun [show cs ":" = [58] from rfl]
          simp only [ite_self]; rw [heads_post w _ k _ (by vrun [h3])]; unfold restM Lh.methodIs; vrun []
          rcases w.bad "putheader" [.str (cs "Content-type"), .str (cs "application/x-www-form-urlencoded")] with _ | e <;> vrun []
          rcases w.bad "putheader" [.str (cs "Content-length"), .str (dec t.length)] with _ | e <;> vrun []
    cases login with
    | none => have := fin_ (main [] (by simp)); exact ⟨⟨[], rfl, by cases get <;> exact this.1⟩, this.2⟩
    | some p =>
      obtain ⟨b, b1, b2, b3, b4, b5⟩ := auth_text p.1 p.2 (hu p rfl)
      have := fin_ (main b (by rintro q ⟨⟩; exact ⟨b1, b4, b5⟩))
      exact ⟨⟨_, ⟨b, _, b2, b3, rfl⟩, by cases get <;> exact this.1⟩, this.2⟩
end PyLean.TextLibs.Rt
