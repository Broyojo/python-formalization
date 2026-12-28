import PyLean.TextLibs.Rt.Send3

/-! Wrong functions for the laws of Send.lean, Send2.lean and Send3.lean, each with actual values for which it sends something else or treats an error in another way -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def quiet_ : String → List V → Option V := fun _ _ => none
/-- The body with other values of some attributes of the handler -/
def withAttrs (l : List (String × V)) (f : V × V → Mv Unit) : V × V → Mv Unit := fun a => do for p in l do setV p.1 a.1 p.2; f a
def outcome (r : Except V Unit × St) : List Nat := (match r.1 with | .ok _ => [0] | .error e => 1 :: enc e) ++ (match r.2.heap 7 "log" with | some v => enc v | none => [])
theorem ends_at {bad last calls r l x} (h : Emits bad last calls r l x) {done : List V} (e : callsOf bad last calls = (done, none)) : outcome x = 0 :: enc (.lst (l ++ done)) := by
  unfold Emits at h; rw [e] at h; unfold outcome; rw [h.1, h.2]; rfl
theorem ends_ok {x r l y} (h : Ended x r l y) {done : List V} (e : x = (done, none)) : outcome y = 0 :: enc (.lst (l ++ done)) := by
  subst e; unfold outcome; rw [h.1, h.2]; rfl
theorem ends_err {bad last calls r l x} (h : Emits bad last calls r l x) {done : List V} {e : V} (e1 : callsOf bad last calls = (done, some e)) (c : isExcV "Exception" e = true) : outcome x = 0 :: enc (.lst (l ++ done ++ [.tup [.str (cs "handleError"), r]])) := by
  unfold Emits at h; rw [e1] at h; unfold Ended at h; dsimp only at h; rw [if_pos c] at h; unfold outcome; rw [h.1, h.2]; rfl

/-- A handler for datagrams, facility 1, and a record of level INFO -/
def sysS : St := stOf [(7, "log", .lst []), (0, "ident", .str (cs "i:")), (0, "append_nul", .bool true), (0, "facility", .int 1), (0, "address", .name "a"), (0, "socket", .name "s"), (0, "unixsocket", .bool false), (0, "socktype", .name "socket.SOCK_DGRAM"), (1, "levelname", .str (cs "INFO")),
  (0, "priority_map", .dct [(.str (cs "INFO"), .str (cs "info"))]), (0, "facility_names", tabV []), (0, "priority_names", tabV [(cs "info", 6), (cs "warning", 4)])]
def sysWo (t : Except V T) : SysW := ⟨t, (.name "n", .bool false, "x"), .name "n", quiet_⟩
theorem sys_at {f : SysW → V × V → Mv Unit} (h : SysLaw f) : outcome (f (sysWo (.ok (cs "m"))) (.obj 0, .obj 1) sysS) = 0 :: enc (.lst [.tup [.str (cs "sendto"), .name "s", .byt (cs "<14>i:m" ++ [0]), .name "a"]]) ∧
    outcome (f (sysWo (.error (.exc "ValueError" []))) (.obj 0, .obj 1) sysS) = 0 :: enc (.lst [.tup [.str (cs "handleError"), .obj 1]]) := by
  have H := fun t => h (sysWo t) sysS 0 1 (some (cs "i:")) (.bool true) (.int 1) (.name "a") (.name "s") (.bool false) "socket.SOCK_DGRAM" (cs "INFO") [(cs "INFO", cs "info")] [] [(cs "info", 6), (cs "warning", 4)] 1 6 [] rfl rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp) (by simp) (by simp [sysWo]) rfl rfl rfl rfl (.inl rfl) rfl (by decide) (fun _ => rfl)
  dsimp only at H
  constructor
  · obtain ⟨b, h1, h2⟩ := (H (.ok (cs "m"))).2.2 (cs "m") rfl (by decide)
    have : b = cs "i:m" ++ [0] := is8_one h1 (enc8_is _ _ (by decide) (by decide))
    subst this
    exact ends_ok h2 (done := [.tup [.str (cs "sendto"), .name "s", .byt (cs "<14>i:m" ++ [0]), .name "a"]]) rfl
  · exact ends_err ((H (.error (.exc "ValueError" []))).1 _ rfl) rfl rfl
/-- The NUL at the end forgotten; the ident forgotten; each level a warning; facility and priority changed; an error that goes on to the program. -/
theorem sys_wrong : ¬SysLaw (fun w => withAttrs [("append_nul", .bool false)] (Lh.sysEmit (Wsys w))) ∧ ¬SysLaw (fun w => withAttrs [("ident", .str [])] (Lh.sysEmit (Wsys w))) ∧ ¬SysLaw (fun w => withAttrs [("priority_map", .dct [])] (Lh.sysEmit (Wsys w))) ∧
    ¬SysLaw (fun w => withAttrs [("facility", .int 6), ("priority_map", .dct [(.str (cs "INFO"), .str (cs "u"))]), ("priority_names", tabV [(cs "u", 1)])] (Lh.sysEmit (Wsys w))) ∧ ¬SysLaw (fun w a => do Lh.sysSend (Wsys w) a.1 (← Lh.sysBytes (Wsys w) a.1 a.2)) :=
  ⟨fun h => no (sys_at h).1, fun h => no (sys_at h).1, fun h => no (sys_at h).1, fun h => no (sys_at h).1, fun h => no (sys_at h).2⟩

/-- A handler with a login by TLS, no port, and two addresses -/
def mailS : St := stOf [(7, "log", .lst []), (0, "mailhost", .str (cs "h")), (0, "mailport", .none), (0, "timeout", .int 5), (0, "fromaddr", .str (cs "f")), (0, "toaddrs", .lst [.str (cs "a"), .str (cs "b")]), (0, "subject", .str (cs "s")), (0, "username", .str (cs "u")), (0, "password", .str (cs "p")), (0, "secure", .tup [.str (cs "k")])]
def mailWo (t : Except V T) : MailW := ⟨t, .name "now", quiet_⟩
def helo : List V := [.tup [.str (cs "SMTP"), .str (cs "h"), .int 25, .int 5]]
theorem mail_at {f : MailW → V × V → Mv Unit} (h : MailLaw f) : outcome (f (mailWo (.ok (cs "m"))) (.obj 0, .obj 1) mailS) = 0 :: enc (.lst (helo ++ [.tup [.str (cs "context"), .none, .str (cs "k")], .tup [.str (cs "ehlo")], .tup [.str (cs "starttls"), .name "context"], .tup [.str (cs "ehlo")], .tup [.str (cs "login"), .str (cs "u"), .str (cs "p")],
      .tup [.str (cs "send_message"), .lst [.tup [.str (cs "From"), .str (cs "f")], .tup [.str (cs "To"), .str (cs "a,b")], .tup [.str (cs "Subject"), .str (cs "s")], .tup [.str (cs "Date"), .name "now"]], .str (cs "m")], .tup [.str (cs "quit")]])) ∧
    outcome (f (mailWo (.error (.exc "ValueError" []))) (.obj 0, .obj 1) mailS) = 0 :: enc (.lst (helo ++ [.tup [.str (cs "handleError"), .obj 1]])) := by
  have H := fun t => (h (mailWo t) mailS 0 1 (.str (cs "h")) .none (.int 5) (.str (cs "f")) (.str (cs "s")) (.str (cs "u")) (.str (cs "p")) [cs "a", cs "b"] (some [.str (cs "k")]) [] (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp) (fun _ => rfl)).1
  exact ⟨ends_at (H (.ok (cs "m"))) rfl, ends_err (H (.error (.exc "ValueError" []))) rfl rfl⟩
/-- Key and certificate changed; no TLS; only the first address; the port None; an error that goes on. -/
theorem mail_wrong : ¬MailLaw (fun w a => do let v ← attrV "secure" a.1; let l ← (match v with | .tup [a] => pure (.tup [.none, a]) | .tup [a, b] => pure (.tup [b, a]) | v => pure v : Mv V); withAttrs [("secure", l)] (Lh.mailEmit (Wmail w)) a) ∧ ¬MailLaw (fun w => withAttrs [("secure", .none)] (Lh.mailEmit (Wmail w))) ∧
    ¬MailLaw (fun w a => do let v ← attrV "toaddrs" a.1; let l ← (match v with | .lst l => pure (.lst (l.take 1)) | v => pure v : Mv V); withAttrs [("toaddrs", l)] (Lh.mailEmit (Wmail w)) a) ∧ ¬MailLaw (fun w => Lh.mailEmit (vW (also (mailT w) base) cmps [("smtplib.SMTP_PORT", .none)])) ∧ ¬MailLaw (fun w a => Lh.mailSend (Wmail w) a.1 a.2) :=
  ⟨fun h => no (mail_at h).1, fun h => no (mail_at h).1, fun h => no (mail_at h).1, fun h => no (mail_at h).1, fun h => no (mail_at h).2⟩

/-- A handler with credentials -/
def httpS (url m : T) : St := stOf [(7, "log", .lst []), (0, "host", .str (cs "h:8")), (0, "url", .str url), (0, "method", .str m), (0, "secure", .bool false), (0, "context", .none), (0, "credentials", .tup [.str (cs "u"), .str (cs "p")]), (1, "__dict__", .name "d")]
def httpWo : HttpW := ⟨fun _ => .ok (cs "x=1"), quiet_⟩
def authL : V := .tup [.str (cs "putheader"), .str (cs "Authorization"), .str (cs "Basic dTpw")]
theorem is64_one {b x : List Nat} (h : Is64 b x) : ∀ {x'}, Is64 b x' → x = x' := by
  induction h with
  | nil => intro x' h; cases h; rfl
  | one a b => intro x' h; generalize e : [_] = u at h; cases h <;> simp at e; congr 1; (congr 1; omega); congr 1; congr 1; omega
  | two a b c => intro x' h; generalize e : [_, _] = u at h; cases h <;> simp at e; obtain ⟨e1, e2⟩ := e; congr 1; (congr 1; omega); congr 1; (congr 1; omega); congr 1; congr 1; omega
  | three a b c d _ ih => intro x' h; generalize e : (_ :: _ :: _ :: _ : List Nat) = u at h; cases h <;> simp at e; obtain ⟨e1, e2, e3, rfl⟩ := e; rw [ih ‹_›]; congr 1; (congr 1; omega); congr 1; (congr 1; omega); congr 1; (congr 1; omega); congr 1; congr 1; omega
theorem http_at {f : HttpW → V × V → Mv Unit} (h : HttpLaw f) : outcome (f httpWo (.obj 0, .obj 1) (httpS (cs "/a?b") (cs "GET"))) = 0 :: enc (.lst [.tup [.str (cs "HTTPConnection"), .str (cs "h:8")], .tup [.str (cs "putrequest"), .str (cs "GET"), .str (cs "/a?b&x=1")], authL, .tup [.str (cs "endheaders")], .tup [.str (cs "getresponse")]]) ∧
    outcome (f httpWo (.obj 0, .obj 1) (httpS (cs "/a") (cs "POST"))) = 0 :: enc (.lst [.tup [.str (cs "HTTPConnection"), .str (cs "h:8")], .tup [.str (cs "putrequest"), .str (cs "POST"), .str (cs "/a")], .tup [.str (cs "putheader"), .str (cs "Content-type"), .str (cs "application/x-www-form-urlencoded")],
      .tup [.str (cs "putheader"), .str (cs "Content-length"), .str (cs "3")], authL, .tup [.str (cs "endheaders")], .tup [.str (cs "send"), .byt (cs "x=1")], .tup [.str (cs "getresponse")]]) := by
  have a1 : Is64 (cs "u:p") (cs "dTpw") := by have := enc64_is (cs "u:p") (by decide); rwa [show enc64 (cs "u:p") = cs "dTpw" by decide +kernel] at this
  constructor
  · obtain ⟨a, ⟨b, x, h1, h2, rfl⟩, h3⟩ := (h httpWo (httpS (cs "/a?b") (cs "GET")) 0 1 (cs "h:8") (cs "/a?b") true (.bool false) .none (.name "d") (some (cs "u", cs "p")) [] rfl rfl rfl rfl rfl rfl rfl rfl (by simp) (by decide) (by rintro t ⟨⟩; decide) (fun _ => rfl)).1
    have : b = cs "u:p" := is8_one h1 (enc8_is _ _ (by decide) (by decide))
    subst this
    have : x = cs "dTpw" := is64_one h2 a1
    subst this
    exact ends_at h3 rfl
  · obtain ⟨a, ⟨b, x, h1, h2, rfl⟩, h3⟩ := (h httpWo (httpS (cs "/a") (cs "POST")) 0 1 (cs "h:8") (cs "/a") false (.bool false) .none (.name "d") (some (cs "u", cs "p")) [] rfl rfl rfl rfl rfl rfl rfl rfl (by simp) (by decide) (by rintro t ⟨⟩; decide) (fun _ => rfl)).1
    have : b = cs "u:p" := is8_one h1 (enc8_is _ _ (by decide) (by decide))
    subst this
    have : x = cs "dTpw" := is64_one h2 a1
    subst this
    exact ends_at h3 rfl
/-- Always `?` before the form; the password forgotten; user and password without base64; the form of a POST behind the url too. -/
theorem http_wrong : ¬HttpLaw (fun w => Lh.httpEmit (vX (also (connT w) (also (httpT w) base)) cmps [] (fun n a => match n, a with | "_.find(_)", _ => pure (-1) | n, a => httpN n a) attrV)) ∧
    ¬HttpLaw (fun w => withAttrs [("credentials", .tup [.str (cs "u"), .str []])] (Lh.httpEmit (Whttp w))) ∧
    ¬HttpLaw (fun w => Lh.httpEmit (vX (also (fun n a => match n, a with | "base64.b64encode(_)", [v] => some (pure v) | _, _ => none) (also (connT w) (also (httpT w) base))) cmps [] httpN attrV)) ∧
    ¬HttpLaw (fun w a => do let v ← attrV "url" a.1; let m ← attrV "method" a.1; match v, m with | .str u, .str [80, 79, 83, 84] => withAttrs [("url", .str (u ++ cs "?x=1"))] (Lh.httpEmit (Whttp w)) a | _, _ => Lh.httpEmit (Whttp w) a) :=
  ⟨fun h => no (http_at h).1, fun h => no (http_at h).1, fun h => no (http_at h).1, fun h => no (http_at h).2⟩
end PyLean.TextLibs.Rt
