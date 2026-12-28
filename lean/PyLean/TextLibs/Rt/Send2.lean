import PyLean.TextLibs.Rt.Send

/-! `SMTPHandler.emit` and `HTTPHandler.emit` on actual values: the message or the request that they send, the calls and their order, and what an error does -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

theorem ends_out {W : World St V} {bad : String → List V → Option V} (hb : ∀ x, bad "handleError" x = none) (hi : W.isExc = isExcV) (hc : ∀ k r, W.call "_.handleError(_)" [k, r] = out bad "handleError" [r] .none) {m : Mv Unit} {s s' : St} {k r : V} {l : List V} {x : List V × Option V}
    (e : m s = (match x.2 with | none => .ok () | some e => .error e, s')) (hl : s'.heap 7 "log" = some (.lst (l ++ x.1))) : Ended x r l (tryX m (on W "Exception" fun _ => do_ W "_.handleError(_)" [k, r]) s) := by
  unfold Ended tryX; rw [e]
  rcases x.2 with _ | e
  · exact ⟨rfl, hl⟩
  · dsimp only
    unfold on; rw [hi]
    rcases c : isExcV "Exception" e with _ | _
    · simp only [Bool.false_eq_true, if_false]; exact ⟨True.intro, hl⟩
    · simp only [if_true]; vrun [hc, hb]; exact noted_log hl _

/-! ### `SMTPHandler.emit` -/

/-- What `format` gives for the record or raises, the local time, and which calls raise -/
structure MailW where
  text : Except V T
  time : V
  bad : String → List V → Option V
/-- The message that is made is the object 8: its attribute `[]` is the list of its headers in their order, and `text` its content. `send_message` is written down with both. -/
def mailT (w : MailW) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "import smtplib", [] => some (pure .none)
  | "from email.message import EmailMessage", [] => some (pure .none)
  | "import email.utils", [] => some (pure .none)
  | "import ssl", [] => some (pure .none)
  | "smtplib.SMTP(_, _, timeout=_)", l => some (out w.bad "SMTP" l (.name "smtp"))
  | "EmailMessage()", [] => some do setV "[]" (.obj 8) (.lst []); return .obj 8
  | "_[_] = _", [.obj 8, .str h, v] => some (appendM 8 (.tup [.str h, v]))
  | "_.getSubject(_)", [k, r] => some (Lh.attrOf W0 "subject" (k, r))
  | "email.utils.localtime()", [] => some (pure w.time)
  | "_.format(_)", [.obj _, _] => some (match w.text with | .ok t => pure (.str t) | .error e => raise e)
  | "_.set_content(_)", [.obj 8, t] => some do setV "text" (.obj 8) t; return .none
  | "ssl._create_stdlib_context(certfile=_, keyfile=_)", l => some (out w.bad "context" l (.name "context"))
  | "_.ehlo()", [_] => some (out w.bad "ehlo" [] .none)
  | "_.starttls(context=_)", [_, c] => some (out w.bad "starttls" [c] .none)
  | "_.login(_, _)", [_, u, p] => some (out w.bad "login" [u, p] .none)
  | "_.send_message(_)", [_, .obj 8] => some do out w.bad "send_message" [← inside 8, ← attrV "text" (.obj 8)] .none
  | "_.quit()", [_] => some (out w.bad "quit" [] .none)
  | "_.handleError(_)", [_, r] => some (out w.bad "handleError" [r] .none)
  | _, _ => none
rtable mailT
abbrev Wmail (w : MailW) : World St V := vW (also (mailT w) base) cmps [("smtplib.SMTP_PORT", .int 25)]
/-- The calls of TLS before a login: the certificate is the second item of `secure`, the key the first; None for one that is not there -/
def tlsOf : Option (List V) → List (String × List V)
  | none => []
  | some l => [("context", [(l[1]?).getD .none, (l[0]?).getD .none]), ("ehlo", []), ("starttls", [.name "context"]), ("ehlo", [])]
/-- `emit(record)`: a connection to the host, with the port, or 25 for a false one, and the timeout; then for a true `username` the login, before which, if `secure` is not None, comes TLS with a context whose certificate is the second item of `secure` and whose key is the first (None for one that is not there): ehlo, starttls, ehlo; then one message is sent, whose headers are From, To, Subject and Date in this order, To with all of the addresses with a comma between two, and whose content is the text that `format` gives for the record; then quit. An exception of `format` comes when there is only the connection. The first exception ends the calls: an Exception goes to `handleError` with the record, another one goes on. The attributes of all other objects are as before. -/
def MailLaw (f : MailW → V × V → Mv Unit) : Prop := ∀ (w : MailW) (s : St) (k r : Nat) (host port timeout sender subject user pw : V) (to : List T) (secure : Option (List V)) (l : List V),
  let get := s.heap k
  k ≠ 8 → s.heap 7 "log" = some (.lst l) → get "mailhost" = some host → get "mailport" = some port → get "timeout" = some timeout → get "fromaddr" = some sender → get "toaddrs" = some (.lst (to.map .str)) → get "subject" = some subject → get "username" = some user →
  get "password" = some pw → get "secure" = some ((secure.map V.tup).getD .none) → (∀ j, port ≠ .obj j) → (∀ j, user ≠ .obj j) → (∀ x, w.bad "handleError" x = none) →
  let done := f w (.obj k, .obj r) s
  let connect := ("SMTP", [host, if truthV port = true then port else .int 25, timeout])
  let login := if truthV user = true then tlsOf secure ++ [("login", [user, pw])] else []
  (match w.text with
    | .error e => Emits w.bad (some e) [connect] (.obj r) l done
    | .ok t => Emits w.bad none (connect :: login ++ [("send_message", [.lst [.tup [.str (cs "From"), sender], .tup [.str (cs "To"), .str ((cs ",").intercalate to)], .tup [.str (cs "Subject"), subject], .tup [.str (cs "Date"), w.time]], .str t]), ("quit", [])]) (.obj r) l done) ∧
  ∀ j a, ¬(j = 7 ∧ a = "log") → j ≠ 8 → done.2.heap j a = s.heap j a
def MailReal : Prop := MailLaw fun w => Lh.mailEmit (Wmail w)

/-- The calls of a body and its exception, and that nothing but the log and the message changes -/
def Ran (bad : String → List V → Option V) (last : Option V) (calls : List (String × List V)) (m : Mv Unit) (s : St) (l : List V) : Prop :=
  ∃ s', m s = (match (callsOf bad last calls).2 with | none => .ok () | some e => .error e, s') ∧ s'.heap 7 "log" = some (.lst (l ++ (callsOf bad last calls).1)) ∧ ∀ j a, ¬(j = 7 ∧ a = "log") → j ≠ 8 → s'.heap j a = s.heap j a
theorem noted_other (s : St) (x : V) (j : Nat) (a : String) (h : ¬(j = 7 ∧ a = "log")) : (noted s x).heap j a = s.heap j a := by unfold noted; split <;> simp [Heap.set, h]
theorem calls_app (bad : String → List V → Option V) (last : Option V) : ∀ a b : List (String × List V), callsOf bad last (a ++ b) = match callsOf bad none a with | (x, none) => (x ++ (callsOf bad last b).1, (callsOf bad last b).2) | (x, some e) => (x, some e)
  | [], b => rfl
  | (n, y) :: a, b => by
    simp only [List.cons_append, callsOf]
    cases bad n y with
    | some e => rfl
    | none => dsimp only; rw [calls_app bad last a b]; rcases callsOf bad none a with ⟨x, _ | e⟩ <;> rfl
/-- One call and then the rest -/
theorem ran_out {bad last n a r c} {f : V → Mv Unit} {s : St} {l : List V} (hl : s.heap 7 "log" = some (.lst l)) (h : bad n a = none → Ran bad last c (f r) (noted s (.tup (.str (cs n) :: a))) (l ++ [.tup (.str (cs n) :: a)])) : Ran bad last ((n, a) :: c) (out bad n a r >>= f) s l := by
  unfold Ran; rw [bind_run, out_run]; simp only [callsOf]
  rcases b : bad n a with _ | e
  · obtain ⟨s', h1, h2, h3⟩ := h b
    exact ⟨s', h1, by rw [h2]; simp, fun j a c d => by rw [h3 j a c d, noted_other s _ j a c]⟩
  · exact ⟨_, rfl, noted_log hl _, fun j a c _ => noted_other s _ j a c⟩
theorem ran_eq {bad last c m m' s l} (h : Ran bad last c m' s l) (e : m s = m' s) : Ran bad last c m s l := by obtain ⟨s', h1, h2⟩ := h; exact ⟨s', by rw [e, h1], h2⟩
theorem ran_done {bad s l} (hl : s.heap 7 "log" = some (.lst l)) : Ran bad none [] (pure ()) s l := ⟨s, rfl, by simpa [callsOf] using hl, fun _ _ _ _ => rfl⟩
/-- A step that only changes the message -/
theorem ran_after {bad last c m s l} {H : Heap → Heap} (hs : ∀ h j a, j ≠ 8 → H h j a = h j a) (h : Ran bad last c m { s with heap := H s.heap } l) : Ran bad last c (afterH H m) s l := by
  obtain ⟨t, h1, h2, h3⟩ := h; exact ⟨t, h1, h2, fun j a x y => by rw [h3 j a x y]; exact hs _ j a y⟩
theorem login_ran (w : MailW) (s : St) (k : Nat) (user pw : V) (secure : Option (List V)) (l : List V) (rest : List (String × List V)) (g : Unit → Mv Unit) (hl : s.heap 7 "log" = some (.lst l)) (h1 : s.heap k "username" = some user) (h2 : s.heap k "password" = some pw)
    (h3 : s.heap k "secure" = some ((secure.map V.tup).getD .none)) (hu : ∀ j, user ≠ .obj j)
    (hg : ∀ s' l', s'.heap 7 "log" = some (.lst l') → (∀ a, a ≠ "log" → ∀ j, s'.heap j a = s.heap j a) → Ran w.bad none rest (g ()) s' l') :
    Ran w.bad none ((if truthV user = true then tlsOf secure ++ [("login", [user, pw])] else []) ++ rest) (Lh.mailLogin (Wmail w) (.obj k) (.name "smtp") >>= g) s l := by
  have tu : ∀ s, truthM user s = (.ok (truthV user), s) := truthM_plain hu
  have at_i : ∀ (i : Nat) (x : List V) (s : St), s.heap k "secure" = some (.tup x) → Lh.secureAt (Wmail w) (.obj k) i s = (.ok ((x[i]?).getD .none), s) := by
    intro i x s h
    unfold Lh.secureAt tryX; vrun [h]
    unfold at_; simp only [Int.natCast_nonneg, if_true, Int.toNat_natCast]
    cases x[i]? with
    | some v => rfl
    | none => rfl
  have tail : ∀ s' l', s'.heap 7 "log" = some (.lst l') → (∀ a, a ≠ "log" → ∀ j, s'.heap j a = s.heap j a) →
      Ran w.bad none (("login", [user, pw]) :: rest) (out w.bad "login" [user, pw] .none >>= fun _ => g ()) s' l' := by
    intro s' l' a b; exact ran_out a fun _ => hg _ _ (noted_log a _) fun x hx j => by rw [noted_get _ _ _ _ hx, b x hx]
  cases ht : truthV user with
  | false => refine ran_eq (hg s l hl fun _ _ _ => rfl) ?_; unfold Lh.mailLogin; vrun [h1, tu, ht]
  | true =>
    simp only [if_true]
    cases secure with
    | none =>
      refine ran_eq (tail s l hl fun _ _ _ => rfl) ?_
      unfold Lh.mailLogin; vrun [h1, h2, h3, tu, ht, Option.map_none]
      cases w.bad "login" [user, pw] <;> rfl
    | some x =>
      simp only [Option.map_some, Option.getD_some] at h3
      refine ran_eq (m' := out w.bad "context" [(x[1]?).getD .none, (x[0]?).getD .none] (.name "context") >>= fun _ => out w.bad "ehlo" [] .none >>= fun _ => out w.bad "starttls" [.name "context"] .none >>= fun _ => out w.bad "ehlo" [] .none >>= fun _ => out w.bad "login" [user, pw] .none >>= fun _ => g ()) ?_ ?_
      · refine ran_out hl fun _ => ran_out (noted_log hl _) fun _ => ran_out (noted_log (noted_log hl _) _) fun _ => ran_out (noted_log (noted_log (noted_log hl _) _) _) fun _ => tail _ _ (noted_log (noted_log (noted_log (noted_log hl _) _) _) _) fun a ha j => ?_
        rw [noted_get _ _ _ _ ha, noted_get _ _ _ _ ha, noted_get _ _ _ _ ha, noted_get _ _ _ _ ha]
      · have a0 := at_i 0 x s h3
        have a1 := at_i 1 x s h3
        simp only [Int.ofNat_zero, Int.ofNat_one, Int.natCast_zero, Int.natCast_one] at a0 a1
        unfold Lh.mailLogin; vrun [h1, h3, tu, ht, a0, a1]
        rcases w.bad "context" [(x[1]?).getD .none, (x[0]?).getD .none] with _ | e <;> vrun []
        rcases w.bad "ehlo" [] with _ | e <;> vrun []
        rcases w.bad "starttls" [.name "context"] with _ | e <;> vrun []
        vrun [h1, h2]
        rcases w.bad "login" [user, pw] with _ | e <;> vrun []
theorem mailReal_proven : MailReal := by
  intro w s k r host port timeout sender subject user pw to secure l
  dsimp only
  intro hk hl h1 h2 h3 h4 h5 h6 h7 h8 h9 n1 n2 hb
  have tp : truthM port s = (.ok (truthV port), s) := truthM_plain n1 s
  have jn : ∀ s : St, joinM (cs ",") (to.map .str) s = (.ok (.str ((cs ",").intercalate to)), s) := by intro s; unfold joinM; rw [strs_map]; rfl
  have hp : (if (!truthV port) = false then port else V.int 25) = if truthV port = true then port else .int 25 := by cases truthV port <;> rfl
  -- what is done outside, once the port is known
  have run_ : (match w.text with
      | .error e => Ran w.bad (some e) [("SMTP", [host, if truthV port = true then port else .int 25, timeout])] (Lh.mailSend (Wmail w) (.obj k) (.obj r)) s l
      | .ok t => Ran w.bad none (("SMTP", [host, if truthV port = true then port else .int 25, timeout]) :: ((if truthV user = true then tlsOf secure ++ [("login", [user, pw])] else []) ++
          [("send_message", [.lst [.tup [.str (cs "From"), sender], .tup [.str (cs "To"), .str ((cs ",").intercalate to)], .tup [.str (cs "Subject"), subject], .tup [.str (cs "Date"), w.time]], .str t]), ("quit", [])])) (Lh.mailSend (Wmail w) (.obj k) (.obj r)) s l) := by
    have k8 : ¬(k = 8) := hk
    rcases ht : w.text with e | t
    · dsimp only
      refine ran_eq (m' := out w.bad "SMTP" [host, if truthV port = true then port else .int 25, timeout] (.name "smtp") >>= fun _ => afterH (fun h => h.set 8 "[]" (.lst [.tup [.str (cs "From"), sender], .tup [.str (cs "To"), .str ((cs ",").intercalate to)], .tup [.str (cs "Subject"), subject], .tup [.str (cs "Date"), w.time]])) (raise e)) ?_ ?_
      · refine ran_out hl fun _ => ⟨_, rfl, ?_, fun j a _ c => ?_⟩
        · simp only [set_get]; rw [if_neg (by simp), noted_log hl]; simp [callsOf]
        · simp only [set_get]; rw [if_neg (by simp [c])]
      · unfold Lh.mailSend join
        cases c : truthV port <;> vrun [h1, h2, h3, tp, c] <;> rcases w.bad "SMTP" _ with _ | e' <;> vrun [setV_run, h4, h5, h6, jn, ht, Lh.attrOf, set_set, List.nil_append, List.cons_append]
    · dsimp only
      refine ran_eq (m' := out w.bad "SMTP" [host, if truthV port = true then port else .int 25, timeout] (.name "smtp") >>= fun _ => afterH (fun h => (h.set 8 "[]" (.lst [.tup [.str (cs "From"), sender], .tup [.str (cs "To"), .str ((cs ",").intercalate to)], .tup [.str (cs "Subject"), subject], .tup [.str (cs "Date"), w.time]])).set 8 "text" (.str t)) (Lh.mailLogin (Wmail w) (.obj k) (.name "smtp") >>= fun _ => do_ (Wmail w) "_.send_message(_)" [.name "smtp", .obj 8] >>= fun _ => do_ (Wmail w) "_.quit()" [.name "smtp"])) ?_ ?_
      · refine ran_out hl fun _ => ran_after (fun h j a c => ?_) (login_ran w _ k user pw secure _ _ _ ?_ ?_ ?_ ?_ n2 fun s' l' a b => ?_)
        · simp only [set_get]; rw [if_neg (by simp [c]), if_neg (by simp [c])]
        · simp only [set_get]; rw [if_neg (by simp), if_neg (by simp)]; exact noted_log hl _
        · vrun [h7]
        · vrun [h8]
        · vrun [h9]
        · have b1 := b "[]" (by decide) 8
          have b2 := b "text" (by decide) 8
          simp only [set_get] at b1 b2
          simp at b1 b2
          refine ran_eq (m' := out w.bad "send_message" [.lst [.tup [.str (cs "From"), sender], .tup [.str (cs "To"), .str ((cs ",").intercalate to)], .tup [.str (cs "Subject"), subject], .tup [.str (cs "Date"), w.time]], .str t] .none >>= fun _ => out w.bad "quit" [] .none >>= fun _ => pure ()) (ran_out a fun _ => ran_out (noted_log a _) fun _ => ran_done (noted_log (noted_log a _) _)) ?_
          vrun [inside, b1, b2]
          rcases w.bad "send_message" _ with _ | e <;> vrun []
      · unfold Lh.mailSend join
        cases c : truthV port <;> vrun [h1, h2, h3, tp, c] <;> rcases w.bad "SMTP" _ with _ | e' <;> vrun [setV_run, h4, h5, h6, jn, ht, Lh.attrOf, set_set, List.nil_append, List.cons_append]
  rcases ht : w.text with e | t <;> rw [ht] at run_ <;> obtain ⟨s', a1, a2, a3⟩ := run_ <;> refine ⟨ends_out hb rfl (fun _ _ => rfl) a1 a2, fun j a c d => ?_⟩
  all_goals
    show (tryX _ _ s).2.heap j a = _
    unfold tryX; rw [a1]
    split
    · rename_i x y z e1; cases h : (callsOf _ _ _).2 <;> rw [h] at e1 <;> simp at e1
      obtain ⟨rfl, rfl⟩ := e1
      unfold on; split
      · rename_i q; split at q <;> simp at q; subst q; vrun [hb]; rw [noted_other _ _ _ _ c]; exact a3 j a c d
      · exact a3 j a c d
    · exact a3 j a c d
end PyLean.TextLibs.Rt
