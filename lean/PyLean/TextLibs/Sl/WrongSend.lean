import PyLean.TextLibs.Sl.WrongCmds

/-! Lib/smtplib.py: auth and its mechanisms, login, starttls, sendmail, send_message, SMTP_SSL, LMTP and prompt: the laws as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The globals of the module: _have_cram_md5_support and _have_ssl -/
def sG (cram : Bool := true) (ssl : Bool := true) : S := have_ [("_have_cram_md5_support", .bool cram), ("_have_ssl", .bool ssl)]

/-! ### auth -/
theorem auth_wrong {p : Nat → AuthArgs → World → S → Option (R V)} (a : AuthArgs) (w : World) (d : (p 9 a w s0).map (look []) ≠ (authRun 9 a w s0).map (look [])) (h : (p 9 a w s0).isSome = true) (g : (authRun 9 a w s0).isSome = true) : ¬AuthLaw p := fun L => by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h; obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 g
  refine d ?_; rw [hy, hz]
  have l1 := L a w s0 _ (authFirst_iff.2 rfl); have l2 := auth_law a w s0 _ (authFirst_iff.2 rfl)
  rcases hf : authFirst a w s0 with ⟨e | r, s'⟩
  · rw [l1.1 e s' hf 9] at hy; rw [l2.1 e s' hf 9] at hz; cases hy; cases hz; rfl
  · rw [runs_one (fun a s x y h1 h2 => by rw [(authStep_iff w a s x).1 h1, (authStep_iff w a s y).1 h2]) ((l1.2 r s' hf y).1 9 hy) ((l2.2 r s' hf z).1 9 hz)]
def auW (l : List A) (ir : A) (cnt : Int := 1) : World := slW [("_auth_challenge_count", .ok (.int cnt))] [("docmd", l), ("f", [ir]), ("encode_base64", [.ok (st "Zg")]), ("base64.decodebytes", [.ok (bytesV (cs "ch"))]), ("repr", [.ok (st "r")]), ("SMTPAuthenticationError", [exn "SMTPAuthenticationError"])]
def auA (m : String := "plain") (i : Option V := none) : AuthArgs := (me1, st m, mth "f", i)
def auN (f : M V → M V) (n : Nat) (a : AuthArgs) (w : World) (s : S) : Option (R V) := (authRun n a w s).map fun r => f (fun _ _ => r) w s
/-- initial_response_ok is not looked at: an initial answer is sent in each case. -/
theorem auth_wrong1 : ¬AuthLaw (fun n a => authRun n (a.1, a.2.1, a.2.2.1, none)) := auth_wrong (auA "PLAIN" (some (.bool false))) (auW [rep 235] (.ok (st "x"))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The default of initial_response_ok is False. -/
theorem auth_wrong2 : ¬AuthLaw (fun n a => authRun n (a.1, a.2.1, a.2.2.1, some (dflt a.2.2.2 (.bool false)))) := auth_wrong (auA "PLAIN") (auW [rep 235] (.ok (st "x"))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The name of the mechanism as it is written -/
theorem auth_wrong3 : ¬AuthLaw (fun n a => auN (giving "docmd" (fun l => match l with | [_, _] => [st "AUTH", st "plain Zg"] | l => l)) n a) := auth_wrong (auA) (auW [rep 235] (.ok (st "x"))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- Another code than 235 and 503 is no error. -/
theorem auth_wrong4 : ¬AuthLaw (auN (passes "SMTPException")) := auth_wrong (auA) (auW [rep 535] (.ok (st "x"))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- One challenge is answered, not more. -/
theorem auth_wrong5 : ¬AuthLaw (fun _ a w s => match authFirst a w s with | (.error e, s) => some (.error e, s) | (.ok r, s) => match authStep a.1 a.2.2.1 r w s with | (.ok (.inr v), s) => some (.ok v, s) | (.ok (.inl r), s) => some (.ok (pair r.1 r.2), s) | (.error e, s) => some (.error e, s)) := auth_wrong (auA) (auW [rep 334, rep 334, rep 235] (.ok (st "x"))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- A server that always asks again gets no error of its own. -/
theorem auth_wrong6 : ¬AuthLaw (auN (retold fun _ => [])) := auth_wrong (auA) (auW [rep 334] (.ok (st "x")) 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### auth_cram_md5, auth_plain, auth_login -/
def chA (c : Option String) : V × Option V := (me1, c.map st)
def upW (c : Int := 1) : World := slW [("user", .ok (st "u")), ("password", .ok (st "p")), ("_auth_challenge_count", .ok (.int c))] [("hmac.HMAC", [o 7]), ("hexdigest", [.ok (st "ff")])]
def CramL (p : V × Option V → M V) : Prop := Obeys CramAt p
theorem cram_wrong {p : V × Option V → M V} (c s) (d : look [] (p (chA c) (upW) s) ≠ look [] (cramM (chA c) (upW) s)) : ¬CramL p := not_obeys (f := cramM) (fun _ _ _ _ => cram_iff) [] _ _ s d
theorem cram_wrong1 : ¬CramL (fun a => cramM (a.1, some (dflt a.2 (st "")))) := cram_wrong none sG (by decide +kernel)
theorem cram_wrong2 : ¬CramL (fun a => reArg "hmac.HMAC" (List.take 2) (cramM a)) := cram_wrong (some "c") sG (by decide +kernel)
theorem cram_wrong3 : ¬CramL (fun a => passes "SMTPException" (cramM a)) := cram_wrong (some "c") (sG false) (by decide +kernel)
theorem cram_wrong4 : ¬CramL (fun a => onAnswer (fun v => if v = st "u ff" then st "ff" else v) (cramM a)) := cram_wrong (some "c") sG (by decide +kernel)
def PlainL (p : V × Option V → M V) : Prop := Obeys PlainAt p
theorem plain_wrong {p : V × Option V → M V} (c) (d : look [] (p (chA c) (upW) s0) ≠ look [] (plainM (chA c) (upW) s0)) : ¬PlainL p := not_obeys (f := plainM) (fun _ _ _ _ => plain_iff) [] _ _ s0 d
theorem plain_wrong1 : ¬PlainL (fun a => onAnswer (fun _ => st "u\x00p") (plainM a)) := plain_wrong none (by decide +kernel)
theorem plain_wrong2 : ¬PlainL (fun a => onAnswer (fun _ => st "\x00p\x00u") (plainM a)) := plain_wrong none (by decide +kernel)
/-- Nothing is said to a challenge. -/
theorem plain_wrong3 : ¬PlainL (fun a => if dflt a.2 .none = .none then plainM a else return .none) := plain_wrong (some "c") (by decide +kernel)
def LoginNameL (p : V × Option V → M V) : Prop := Obeys LoginNameAt p
theorem loginName_wrong {p : V × Option V → M V} (c n) (d : look [] (p (chA c) (upW n) s0) ≠ look [] (loginM (chA c) (upW n) s0)) : ¬LoginNameL p := not_obeys (f := loginM) (fun _ _ _ _ => loginName_iff) [] _ _ s0 d
theorem loginName_wrong1 : ¬LoginNameL (fun a => if dflt a.2 .none = .none then readP a.1 "user" else readP a.1 "password") := loginName_wrong (some "c") 1 (by decide +kernel)
theorem loginName_wrong2 : ¬LoginNameL (fun a => readP a.1 "user") := loginName_wrong (some "c") 2 (by decide +kernel)
/-- The count is asked without a challenge, too. -/
theorem loginName_wrong3 : ¬LoginNameL (fun a => loginM (a.1, some (dflt a.2 (st "")))) := loginName_wrong none 2 (by decide +kernel)

/-! ### login, starttls -/
def lgW (h : A) (m : String) (l : List A) : World := slW [("esmtp_features", o 5)] [("has_extn", [h]), ("[]", [.ok (st m)]), ("auth", l)]
def lgA (i : Option V := none) : LoginArgs := (me1, st "u", st "p", i)
def badA : A := oops "SMTPAuthenticationError" ["SMTPResponseException", "SMTPException", "OSError"]
def LoginL (p : LoginArgs → M V) : Prop := Obeys LoginAt p
theorem login_wrong {p : LoginArgs → M V} (i w s) (d : look [] (p (lgA i) w s) ≠ look [] (loginA (lgA i) w s)) : ¬LoginL p := not_obeys (f := loginA) (fun _ _ _ _ => login_iff) [] _ w s d
/-- In the order of the server, not of the module -/
theorem login_wrong1 : ¬LoginL (fun a => reArg "getattr" (fun l => match l with | [o, n] => if n = st "auth_plain" then [o, st "auth_login"] else if n = st "auth_login" then [o, st "auth_plain"] else [o, n] | l => l) (loginA a)) := login_wrong none (lgW yes "LOGIN PLAIN" [rep 235]) sG (by decide +kernel)
theorem login_wrong2 : ¬LoginL (fun a => noKw "auth" (loginA a)) := login_wrong none (lgW yes "PLAIN" [rep 235]) sG (by decide +kernel)
/-- One refusal ends the search. -/
theorem login_wrong3 : ¬LoginL (fun a w s => match loginA a { w with run := fun c s => if target c = cs "auth" ∧ c.fn = cs "()" then (rep 235, s.attrs) else w.run c s } s with | (.ok _, s) => (.error (builtinX "SMTPAuthenticationError" ["SMTPResponseException", "SMTPException", "OSError"] (cs "x")), s) | r => r) := login_wrong none (lgW yes "PLAIN LOGIN" [badA, rep 235]) sG (by decide +kernel)
theorem login_wrong4 : ¬LoginL (fun a => passes "SMTPAuthenticationError" (loginA a)) := login_wrong none (lgW yes "PLAIN" [badA]) sG (by decide +kernel)
theorem login_wrong5 : ¬LoginL (fun a => passes "SMTPNotSupportedError" (loginA a)) := login_wrong none (lgW no "PLAIN" [badA]) sG (by decide +kernel)
theorem login_wrong6 : ¬LoginL (fun a => passes "SMTPException" (loginA a)) := login_wrong none (lgW yes "X" [badA]) sG (by decide +kernel)
theorem login_wrong7 : ¬LoginL (fun a => setAs "password" (st "u") (loginA a)) := login_wrong none (lgW yes "PLAIN" [rep 235]) sG (by decide +kernel)
/-- CRAM-MD5 is taken without hmac's md5. -/
theorem login_wrong8 : ¬LoginL (fun a w s => loginA a w { s with attrs := sG.attrs }) := login_wrong none (lgW yes "CRAM-MD5 PLAIN" [rep 235]) (sG false) (by decide +kernel)
/-- The text of a TypeError that a text gives, as esmtp_features, is another one than that of an int. -/
theorem login_wrong9 : ¬LoginL (fun a => retold (fun _ => cs "'str' object is not subscriptable") (loginA a)) := login_wrong none (slW [("esmtp_features", .ok (st "auth"))] [("has_extn", [yes])]) sG (by decide +kernel)
def tlW (h : A) (c : Int) : World := slW [("sock", o 5), ("_host", .ok (st "h"))] [("has_extn", [h]), ("docmd", [rep c]), ("wrap_socket", [o 8]), ("ssl._create_stdlib_context", [o 6]), ("SMTPResponseException", [exn "SMTPResponseException"])]
def TlsL (p : V × Option V → M V) : Prop := Obeys TlsAt p
theorem tls_wrong {p : V × Option V → M V} (c w s) (d : look [] (p (me1, c) w s) ≠ look [] (tlsA (me1, c) w s)) : ¬TlsL p := not_obeys (f := tlsA) (fun _ _ _ _ => tls_iff) [] _ w s d
theorem tls_wrong1 : ¬TlsL (fun a => tlsA (a.1, none)) := tls_wrong (some (.obj 3)) (tlW yes 220) sG (by decide +kernel)
theorem tls_wrong2 : ¬TlsL (fun a => noKw "wrap_socket" (tlsA a)) := tls_wrong none (tlW yes 220) sG (by decide +kernel)
/-- What the server said in the clear is kept. -/
theorem tls_wrong3 : ¬TlsL (fun a => noSet "esmtp_features" (tlsA a)) := tls_wrong none (tlW yes 220) sG (by decide +kernel)
theorem tls_wrong4 : ¬TlsL (fun a => noSet "ehlo_resp" (tlsA a)) := tls_wrong none (tlW yes 220) sG (by decide +kernel)
/-- A refusal is the answer, and the text goes on in the clear. -/
theorem tls_wrong5 : ¬TlsL (fun a => passes "SMTPResponseException" (tlsA a)) := tls_wrong none (tlW yes 454) sG (by decide +kernel)
theorem tls_wrong6 : ¬TlsL (fun a => passes "SMTPNotSupportedError" (tlsA a)) := tls_wrong none (tlW no 220) sG (by decide +kernel)
theorem tls_wrong7 : ¬TlsL (fun a => passes "RuntimeError" (tlsA a)) := tls_wrong none (tlW yes 220) (sG true false) (by decide +kernel)
theorem tls_wrong8 : ¬TlsL (fun a => noSet "file" (tlsA a)) := tls_wrong none (tlW yes 220) sG (by decide +kernel)

/-! ### sendmail, send_message -/
def SendmailL (p : MailCall → M V) : Prop := Obeys SendmailAt p
def smW (ml : Int) (rc : List A) (da : Int := 250) (sz : A := no) : World := slW [("does_esmtp", .ok (.bool true))] [("has_extn", [sz]), ("mail", [rep ml]), ("rcpt", rc), ("data", [rep da]), ("SMTPSenderRefused", [exn "SMTPSenderRefused"]), ("SMTPRecipientsRefused", [exn "SMTPRecipientsRefused"]), ("SMTPDataError", [exn "SMTPDataError"])]
def smA (to : List V := [st "a", st "b"]) : MailCall := { k := k0, o := me1, sender := st "s", to := V.list to, msg := st "m\n", mo := some (V.list [st "x"]), ro := some (V.list [st "y"]) }
theorem sendmail_wrong {p : MailCall → M V} (a w) (d : look [] (p a w s0) ≠ look [] (sendmail a w s0)) : ¬SendmailL p := not_obeys (f := sendmail) (fun _ _ _ _ => sendmail_iff) [] a w s0 d
theorem sendmail_wrong1 : ¬SendmailL (fun a => sendmail { a with mo := none }) := sendmail_wrong smA (smW 250 [rep 250]) (by decide +kernel)
theorem sendmail_wrong2 : ¬SendmailL (fun a => sendmail { a with ro := none }) := sendmail_wrong smA (smW 250 [rep 250]) (by decide +kernel)
/-- No size is told. -/
theorem sendmail_wrong3 : ¬SendmailL (fun a => faked (fun c => decide (target c = cs "has_extn")) no (sendmail a)) := sendmail_wrong smA (smW 250 [rep 250] 250 yes) (by decide +kernel)
/-- One recipient that is refused stops the mail. -/
theorem sendmail_wrong4 : ¬SendmailL (fun a => skip "data" (sendmail a)) := sendmail_wrong smA (smW 250 [rep 250, rep 550]) (by decide +kernel)
/-- Who was refused is not told. -/
theorem sendmail_wrong5 : ¬SendmailL (fun a => onAnswer (fun _ => .dict .nil) (sendmail a)) := sendmail_wrong smA (smW 250 [rep 250, rep 550]) (by decide +kernel)
/-- 251 is a refusal. -/
theorem sendmail_wrong6 : ¬SendmailL (fun a => do let r ← sendmail a; return refill r (.dict (V.list [V.list [st "a", pair 251 (bytesV (cs "m"))]]))) := sendmail_wrong smA (smW 250 [rep 251, rep 250]) (by decide +kernel)
theorem sendmail_wrong7 : ¬SendmailL (fun a => passes "SMTPRecipientsRefused" (sendmail a)) := sendmail_wrong smA (smW 250 [rep 550]) (by decide +kernel)
theorem sendmail_wrong8 : ¬SendmailL (fun a => skip "_rset" (sendmail a)) := sendmail_wrong smA (smW 550 [rep 550]) (by decide +kernel)
/-- 421 is an error like the others: _rset in the place of close -/
theorem sendmail_wrong9 : ¬SendmailL (fun a => altered (fun c => if c.fn = cs "getattr" ∧ c.args.drop 1 = [st "close"] then { c with args := c.args.take 1 ++ [st "_rset"] } else c) (sendmail a)) := sendmail_wrong smA (smW 421 [rep 550]) (by decide +kernel)
theorem sendmail_wrong10 : ¬SendmailL (fun a => skip "close" (sendmail a)) := sendmail_wrong smA (smW 250 [rep 421]) (by decide +kernel)
theorem sendmail_wrong11 : ¬SendmailL (fun a => passes "SMTPDataError" (sendmail a)) := sendmail_wrong smA (smW 250 [rep 250] 554) (by decide +kernel)
/-- A text is taken as its letters. -/
theorem sendmail_wrong12 : ¬SendmailL (fun a => sendmail { a with to := match a.to with | .str t => V.list (t.map fun c => .str [c]) | v => v }) := sendmail_wrong { smA with to := st "ab" } (smW 250 [rep 250]) (by decide +kernel)
/-- An address that cannot be hashed is a key like the others, or its error has the text of hash(). -/
theorem sendmail_wrong13 : ¬SendmailL (fun a => sendmail { a with k := { a.k with noHash := fun _ => none } }) := sendmail_wrong { smA [.obj 5] with k := k1 } (smW 250 [rep 550]) (by decide +kernel)
theorem sendmail_wrong14 : ¬SendmailL (fun a => retold (fun _ => cs "unhashable type: 'C'") (sendmail a)) := sendmail_wrong { smA [.obj 5] with k := k1 } (smW 250 [rep 550]) (by decide +kernel)
/-- As many refusals as addresses, counted by the addresses: (1,) and (True,) are one key, so that data() is called. -/
theorem sendmail_wrong15 : ¬SendmailL (fun a => skip "data" (sendmail a)) := sendmail_wrong (smA [V.list [.int 1], V.list [.bool true]]) (smW 250 [rep 550]) (by decide +kernel)
def SendMessageL (p : MsgCall → M V) : Prop := Obeys SendMessageAt p
def adr (a : String) : V := V.list [st "", st a]
def msW (dates : A) (ga : List A) (h : A := yes) (x : A := no) : World := slW [("policy", o 20)] [("get_all", [dates]), ("in", [yes]), ("email.utils.getaddresses", ga), ("copy.copy", [o 9]), ("io.BytesIO", [o 10]), ("__enter__", [o 11]), ("email.generator.BytesGenerator", [o 12]), ("getvalue", [.ok (bytesV (cs "flat"))]), ("has_extn", [h]), ("clone", [o 21]), ("[]", [.ok (st "v")]), ("__exit__", [x]), ("sendmail", [.ok (.dict .nil)])]
def msA (sender to : V) : MsgCall := { k := k0, o := me1, sender := some sender, to := some to, msg := .obj 2, mo := some (V.list [st "x"]), ro := some (V.list [st "y"]) }
theorem sendMessage_wrong {p : MsgCall → M V} (a w) (d : look [] (p a w s0) ≠ look [] (sendMessage a w s0)) : ¬SendMessageL p := not_obeys (f := sendMessage) (fun _ _ _ _ => sendMessage_iff) [] a w s0 d
def full : MsgCall := msA (st "s") (V.list [st "a"])
/-- The headers without Resent- are read in each case. -/
theorem sendMessage_wrong1 : ¬SendMessageL (fun a => faked (fun c => decide (target c = cs "get_all")) ok (sendMessage a)) := sendMessage_wrong (msA .none (V.list [st "a"])) (msW (.ok (V.list [st "d"])) [.ok (V.list [adr "f"])]) (by decide +kernel)
theorem sendMessage_wrong2 : ¬SendMessageL (fun a => passes "ValueError" (sendMessage a)) := sendMessage_wrong full (msW (.ok (V.list [st "d", st "e"])) []) (by decide +kernel)
/-- The Bcc of the message is sent. -/
theorem sendMessage_wrong3 : ¬SendMessageL (fun a => without "del []" (sendMessage a)) := sendMessage_wrong full (msW ok []) (by decide +kernel)
/-- The message itself loses its Bcc. -/
theorem sendMessage_wrong4 : ¬SendMessageL (fun a => faked (isFn "copy.copy") (.ok a.msg) (sendMessage a)) := sendMessage_wrong full (msW ok []) (by decide +kernel)
/-- An address that is not ascii is sent to each server. -/
theorem sendMessage_wrong5 : ¬SendMessageL (fun a => faked (fun c => decide (target c = cs "has_extn")) yes (sendMessage a)) := sendMessage_wrong (msA (st "é") (V.list [st "a"])) (msW ok [] no) (by decide +kernel)
theorem sendMessage_wrong6 : ¬SendMessageL (fun a => giving "sendmail" (fun l => l.take 3 ++ [V.list [st "x"]] ++ l.drop 4) (sendMessage a)) := sendMessage_wrong (msA (st "é") (V.list [st "a"])) (msW ok []) (by decide +kernel)
theorem sendMessage_wrong7 : ¬SendMessageL (fun a => sendMessage { a with ro := none }) := sendMessage_wrong full (msW ok []) (by decide +kernel)
theorem sendMessage_wrong8 : ¬SendMessageL (fun a => sendMessage { a with mo := none }) := sendMessage_wrong full (msW ok []) (by decide +kernel)
theorem sendMessage_wrong9 : ¬SendMessageL (fun a => noKw "flatten" (sendMessage a)) := sendMessage_wrong full (msW ok []) (by decide +kernel)
/-- The policy without utf8=True -/
theorem sendMessage_wrong10 : ¬SendMessageL (fun a => noKw "clone" (sendMessage a)) := sendMessage_wrong (msA (st "é") (V.list [st "a"])) (msW ok []) (by decide +kernel)
/-- To alone gives the recipients. -/
theorem sendMessage_wrong11 : ¬SendMessageL (fun a => reArg "email.utils.getaddresses" (fun l => match l with | [.cons x (.cons _ _)] => [V.list [x]] | l => l) (sendMessage a)) := sendMessage_wrong (msA (st "s") .none) (msW ok [.ok (V.list [adr "a"])]) (by decide +kernel)
theorem sendMessage_wrong12 : ¬SendMessageL (fun a => lost (sendMessage a)) := sendMessage_wrong full (msW ok []) (by decide +kernel)
/-- The defaults are '' and (), not None. -/
theorem sendMessage_wrong13 : ¬SendMessageL (fun a => sendMessage { a with sender := some (dflt a.sender (st "")) }) := sendMessage_wrong { full with sender := none } (msW ok [.ok (V.list [adr "f"])]) (by decide +kernel)
theorem sendMessage_wrong14 : ¬SendMessageL (fun a => sendMessage { a with to := some (dflt a.to .nil) }) := sendMessage_wrong { full with to := none } (msW ok [.ok (V.list [adr "f"])]) (by decide +kernel)

/-! ### SMTP_SSL, LMTP, prompt -/
def SslInitL (p : V × InitArgs × Option V → M V) : Prop := Obeys SslInitAt p
theorem sslInit_wrong {p : V × InitArgs × Option V → M V} (c w) (d : look [] (p (me1, host1.2, c) w s0) ≠ look [] (sslInit (me1, host1.2, c) w s0)) : ¬SslInitL p := not_obeys (f := sslInit) (fun _ _ _ _ => sslInit_iff) [] _ w s0 d
theorem sslInit_wrong1 : ¬SslInitL (fun a => sslInit (a.1, a.2.1, none)) := sslInit_wrong (some (.obj 3)) (coW 220) (by decide +kernel)
/-- None is kept as the context. -/
theorem sslInit_wrong2 : ¬SslInitL (fun a => do let _ ← setV a.1 "context" (dflt a.2.2 .none); let _ ← smtpInitA (a.1, a.2.1); return .none) := sslInit_wrong none (coW 220) (by decide +kernel)
/-- The context is stored behind SMTP.__init__, which connects. -/
theorem sslInit_wrong3 : ¬SslInitL (fun a => do let _ ← smtpInitA (a.1, a.2.1); let _ ← setV a.1 "context" (dflt a.2.2 .none); return .none) := sslInit_wrong (some (.obj 3)) (coW 220) (by decide +kernel)
theorem sslInit_wrong4 : ¬SslInitL (fun a => passes "Exception" (sslInit a)) := sslInit_wrong (some (.obj 3)) (coW 554) (by decide +kernel)
def SslSocketL (p : V × V × V × V → M V) : Prop := Obeys SslSocketAt p
def ssW (n : Int) : World := slW [("debuglevel", .ok (.int n)), ("source_address", ok), ("context", o 6), ("_host", .ok (st "n"))] [("socket.create_connection", [o 5]), ("wrap_socket", [o 8])]
theorem sslSocket_wrong {p : V × V × V × V → M V} (n t) (d : look [] (p (me1, st "h", .int 465, t) (ssW n) s0) ≠ look [] (sslSocket (me1, st "h", .int 465, t) (ssW n) s0)) : ¬SslSocketL p := not_obeys (f := sslSocket) (fun _ _ _ _ => sslSocket_iff) [] _ _ s0 d
/-- The socket goes back as it is. -/
theorem sslSocket_wrong1 : ¬SslSocketL (fun a => getSocketA a) := sslSocket_wrong 0 (.int 5) (by decide +kernel)
theorem sslSocket_wrong2 : ¬SslSocketL (fun a => noKw "wrap_socket" (sslSocket a)) := sslSocket_wrong 0 (.int 5) (by decide +kernel)
/-- The host of the call, not self._host -/
theorem sslSocket_wrong3 : ¬SslSocketL (fun a => faked (isAttr "_host") (.ok a.2.1) (sslSocket a)) := sslSocket_wrong 0 (.int 5) (by decide +kernel)
theorem sslSocket_wrong4 : ¬SslSocketL (fun a => sslSocket (a.1, a.2.1, a.2.2.1, .none)) := sslSocket_wrong 0 (.int 0) (by decide +kernel)
def LmtpInitL (p : V × InitArgs → M V) : Prop := Obeys LmtpInitAt p
theorem lmtpInit_wrong {p : V × InitArgs → M V} (a) (d : look [] (p a (coW 220) s0) ≠ look [] (lmtpInit a (coW 220) s0)) : ¬LmtpInitL p := not_obeys (f := lmtpInit) (fun _ _ _ _ => lmtpInit_iff) [] a _ s0 d
theorem lmtpInit_wrong1 : ¬LmtpInitL (fun a => do let _ ← smtpInitA a; return .none) := lmtpInit_wrong host1 (by decide +kernel)
theorem lmtpInit_wrong2 : ¬LmtpInitL (fun a => lmtpInit (a.1, { a.2 with src := none })) := lmtpInit_wrong (me1, { host := some (st "h"), src := some (.int 4) }) (by decide +kernel)
theorem lmtpInit_wrong3 : ¬LmtpInitL (fun a => lmtpInit (a.1, { a.2 with port := none })) := lmtpInit_wrong (me1, { host := some (st "h"), port := some (.int 24) }) (by decide +kernel)
theorem lmtpInit_wrong4 : ¬LmtpInitL (fun a => lmtpInit (a.1, { a.2 with lh := none })) := lmtpInit_wrong (me1, { host := some (st "h"), lh := some (st "me") }) (by decide +kernel)
def LmtpConnectL (p : ConnArgs → M V) : Prop := Obeys LmtpConnectAt p
def lcW (c : A) : World := slW [("debuglevel", .ok (.int 0)), ("default_port", .ok (.int 25)), ("timeout", .ok (.int 9)), ("sock", o 5)] [("getreply", [rep 220]), ("int", [.ok (.int 26)]), ("socket.socket", [o 5]), ("connect", [c])]
theorem lmtpConnect_wrong {p : ConnArgs → M V} (h c) (d : look [] (p (cnA h) (lcW c) s0) ≠ look [] (lmtpConnect (cnA h) (lcW c) s0)) : ¬LmtpConnectL p := not_obeys (f := lmtpConnect) (fun _ _ _ _ => lmtpConnect_iff) [] _ _ s0 d
theorem lmtpConnect_wrong1 : ¬LmtpConnectL connectA := lmtpConnect_wrong "/s" ok (by decide +kernel)
theorem lmtpConnect_wrong2 : ¬LmtpConnectL (fun a => connectA a) := lmtpConnect_wrong "" ok (by decide +kernel)
theorem lmtpConnect_wrong3 : ¬LmtpConnectL (fun a => skip "settimeout" (lmtpConnect a)) := lmtpConnect_wrong "/s" ok (by decide +kernel)
/-- The socket is not closed behind an error. -/
theorem lmtpConnect_wrong4 : ¬LmtpConnectL (fun a => skip "close" (lmtpConnect a)) := lmtpConnect_wrong "/s" ose (by decide +kernel)
theorem lmtpConnect_wrong5 : ¬LmtpConnectL (fun a => passes "OSError" (lmtpConnect a)) := lmtpConnect_wrong "/s" ose (by decide +kernel)
def PromptL (p : V → M V) : Prop := Obeys PromptAt p
theorem prompt_wrong {p : V → M V} (v l) (d : look [] (p v (slW [] [("sys.stdin.readline", [.ok (st l)])]) s0) ≠ look [] (promptM v (slW [] [("sys.stdin.readline", [.ok (st l)])]) s0)) : ¬PromptL p := not_obeys (f := promptM) (fun _ _ _ _ => prompt_iff) [] _ _ s0 d
/-- The line with its end -/
theorem prompt_wrong1 : ¬PromptL (fun p => onAnswer (fun _ => st " a\n") (promptM p)) := prompt_wrong (st "From") " a\n" (by decide +kernel)
theorem prompt_wrong2 : ¬PromptL (fun p => without "sys.stdout.flush" (promptM p)) := prompt_wrong (st "From") "a" (by decide +kernel)
theorem prompt_wrong3 : ¬PromptL (fun p => reArg "sys.stdout.write" (fun _ => [p]) (promptM p)) := prompt_wrong (st "From") "a" (by decide +kernel)
theorem prompt_wrong4 : ¬PromptL (fun p => passes "TypeError" (promptM p)) := prompt_wrong .none "a" (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl
