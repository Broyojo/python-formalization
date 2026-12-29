import PyLean.TextLibs.Sl.Sub
import PyLean.TextLibs.Ut.AutoWrong
import PyLean.TextLibs.Ut.PatchWrong

/-! Lib/smtplib.py: the laws as statements about a function, and wrong functions that they refuse. First the exceptions, the functions of the module, and the connection. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Worlds, and what is done to a function -/
/-- The method with the name n of any object is `mth n`; r: what the calls of each method or function give, one after the other, the last one for all later calls; at_: the other attributes -/
def mth (n : String) : V := V.list [.str (cs n)]
def target (c : Call) : T := if c.fn = cs "()" then (match c.args with | .cons (.str n) .nil :: _ => n | _ => []) else c.fn
def slW (at_ : List (String × A)) (r : List (String × List A) := []) : World := ⟨fun c s =>
  (if c.fn = cs "getattr" then (match c.args with | [_, .str n] => (at_.find? fun x => cs x.1 = n).elim (.ok (V.list [.str n])) (·.2) | _ => ok)
   else match r.find? fun x => cs x.1 = target c with | some (_, l) => l.getD (s.log.filter fun d => decide (target d = target c)).length (l.getLast?.getD ok) | none => if c.fn = cs "bool" then yes else if c.fn = cs "datetime.datetime.now" then o 9 else ok, s.attrs), fun _ _ => ([], none)⟩
def rep (c : Int) (m : V := bytesV (cs "m")) : A := .ok (V.list [.int c, m])
def oops (c : String) (l : List String := []) (t : String := "x") : A := .error (builtinX c l (cs t))
def gone' : A := oops "SMTPServerDisconnected" ["SMTPException", "OSError"]
def ose : A := oops "OSError"
/-- What an exception class of the module gives when it is called -/
def exn (c : String) : A := .ok (excObj (builtinX c ["SMTPException", "OSError"] (cs "e")))
/-- The method n is not called: neither the reading of it nor its call is in the log. -/
def skip {α : Type} (n : String) (m : M α) : M α := fun w s => match m w s with | (r, s') => (r, { s' with log := s'.log.filter fun c => !(isAttr n c) && decide (target c ≠ cs n) })
/-- `x.n = v` is left out. -/
def noSet {α : Type} (n : String) (m : M α) : M α := fun w s => match m w s with | (r, s') => (r, { s' with log := s'.log.filter fun c => !(decide (c.fn = cs "setattr") && decide ((c.args.drop 1).take 1 = [st n])) })
/-- The arguments of the method n are others. -/
def giving {α : Type} (n : String) (g : List V → List V) (m : M α) : M α := altered (fun c => if c.fn = cs "()" ∧ target c = cs n then { c with args := mth n :: g (c.args.drop 1) } else c) m
def noKw {α : Type} (n : String) (m : M α) : M α := altered (fun c => if target c = cs n then { c with kw := [] } else c) m
def argsOf' (n : String) (g : List V → List V) (m : M V) : M V := reArg n g m
/-- `x.a` in the place of `x.b` -/
def attrAs (a b : String) (m : M V) : M V := reArg "getattr" (fun l => match l with | [o, n] => if n = st a then [o, st b] else [o, n] | l => l) m
/-- The answer goes through f. -/
def onAnswer (f : V → V) (m : M V) : M V := fun w s => match m w s with | (.ok v, s) => (.ok (f v), s) | r => r
/-- An exception of the class c is left out: None is given. -/
def passes (c : String) (m : M V) : M V := tryX m [c] fun _ => return .none
def s0 : S := ab
def k0 : Kinds := { name := fun _ => cs "C" }
/-- Object 7 is of a subclass of tuple and has the member "a@b", 8 one of two members; 9 is a text of a subclass of str; 6 is a memoryview of `.a`; 5 cannot be hashed. -/
def k1 : Kinds := { name := fun _ => cs "C", base := (fun n => if n = 7 then some (V.list [st "a@b"]) else if n = 8 then some (V.list [st "a", st "b"]) else if n = 9 then some (st "é") else none), buf := (fun n => if n = 6 then some (cs ".a") else none), noHash := (fun n => if n = 5 then some (typeX (cs "unhashable type: 'C'")) else none), full := fun _ => cs "m.C" }
theorem lawOf {α β : Type} {At : α → World → S → R β → Prop} {f : α → M β} (h : ∀ a w s y, At a w s y ↔ y = f a w s) : Obeys At f := obeys h

/-! ### The exceptions -/
def ResponseL (p : V × V × V → M V) : Prop := Obeys (fun a w s y => PutAll a.1 w y [("smtp_code", a.2.1), ("smtp_error", a.2.2), ("args", V.list [a.2.1, a.2.2])] s) p
def responseA (a : V × V × V) : M V := responseX a.1 a.2.1 a.2.2
theorem response_iff {a w s y} : PutAll a.1 w y [("smtp_code", a.2.1), ("smtp_error", a.2.2), ("args", V.list [a.2.1, a.2.2])] s ↔ y = responseA a w s := putAll_iff
theorem response_wrong {p : V × V × V → M V} (d : look [] (p (me1, .int 5, st "m") (slW []) s0) ≠ look [] (responseA (me1, .int 5, st "m") (slW []) s0)) : ¬ResponseL p := not_obeys (f := responseA) (fun _ _ _ _ => response_iff) [] _ _ s0 d
theorem response_wrong1 : ¬ResponseL (fun a => noSet "args" (responseA a)) := response_wrong (by decide +kernel)
theorem response_wrong2 : ¬ResponseL (fun a => putAll a.1 [("smtp_code", a.2.1), ("smtp_error", a.2.2), ("args", V.list [a.2.2, a.2.1])]) := response_wrong (by decide +kernel)
theorem response_wrong3 : ¬ResponseL (fun a => setAs "smtp_error" a.2.1 (responseA a)) := response_wrong (by decide +kernel)
def SenderL (p : V × V × V × V → M V) : Prop := Obeys (fun a w s y => PutAll a.1 w y [("smtp_code", a.2.1), ("smtp_error", a.2.2.1), ("sender", a.2.2.2), ("args", V.list [a.2.1, a.2.2.1, a.2.2.2])] s) p
def senderA (a : V × V × V × V) : M V := senderX a.1 a.2.1 a.2.2.1 a.2.2.2
theorem sender_iff {a w s y} : PutAll a.1 w y [("smtp_code", a.2.1), ("smtp_error", a.2.2.1), ("sender", a.2.2.2), ("args", V.list [a.2.1, a.2.2.1, a.2.2.2])] s ↔ y = senderA a w s := putAll_iff
theorem sender_wrong {p : V × V × V × V → M V} (d : look [] (p (me1, .int 5, st "m", st "a") (slW []) s0) ≠ look [] (senderA (me1, .int 5, st "m", st "a") (slW []) s0)) : ¬SenderL p := not_obeys (f := senderA) (fun _ _ _ _ => sender_iff) [] _ _ s0 d
/-- The sender is not in args. -/
theorem sender_wrong1 : ¬SenderL (fun a => setAs "args" (V.list [a.2.1, a.2.2.1]) (senderA a)) := sender_wrong (by decide +kernel)
theorem sender_wrong2 : ¬SenderL (fun a => noSet "sender" (senderA a)) := sender_wrong (by decide +kernel)
theorem sender_wrong3 : ¬SenderL (fun a => responseA (a.1, a.2.1, a.2.2.1)) := sender_wrong (by decide +kernel)
def RecipientsL (p : V × V → M V) : Prop := Obeys (fun a w s y => PutAll a.1 w y [("recipients", a.2), ("args", V.list [a.2])] s) p
def recipientsA (a : V × V) : M V := recipientsX a.1 a.2
theorem recipients_iff {a w s y} : PutAll a.1 w y [("recipients", a.2), ("args", V.list [a.2])] s ↔ y = recipientsA a w s := putAll_iff
theorem recipients_wrong {p : V × V → M V} (d : look [] (p (me1, .dict .nil) (slW []) s0) ≠ look [] (recipientsA (me1, .dict .nil) (slW []) s0)) : ¬RecipientsL p := not_obeys (f := recipientsA) (fun _ _ _ _ => recipients_iff) [] _ _ s0 d
/-- `self.args = recipients`, no tuple -/
theorem recipients_wrong1 : ¬RecipientsL (fun a => setAs "args" a.2 (recipientsA a)) := recipients_wrong (by decide +kernel)
theorem recipients_wrong2 : ¬RecipientsL (fun a => noSet "args" (recipientsA a)) := recipients_wrong (by decide +kernel)
theorem recipients_wrong3 : ¬RecipientsL (fun a => noSet "recipients" (recipientsA a)) := recipients_wrong (by decide +kernel)

/-! ### quoteaddr, _addr_only, quotedata, _quote_periods, _fix_eols -/
def adW (a b : String) : World := slW [] [("email.utils.parseaddr", [.ok (V.list [st a, st b])])]
def QuoteaddrL (p : Kinds × V → M V) : Prop := Obeys (fun a => QuoteaddrAt a.1 a.2) p
def quoteaddrA (a : Kinds × V) : M V := quoteaddr a.1 a.2
theorem quoteaddr_wrong {p : Kinds × V → M V} (a : V) (w : World) (d : look [] (p (k1, a) w s0) ≠ look [] (quoteaddrA (k1, a) w s0)) : ¬QuoteaddrL p := not_obeys (f := quoteaddrA) (fun _ _ _ _ => quoteaddr_iff) [] _ w s0 d
/-- The address without < > -/
theorem quoteaddr_wrong1 : ¬QuoteaddrL (fun a => addrOnly a.2) := quoteaddr_wrong (st "a@b") (adW "" "a@b") (by decide +kernel)
/-- `<%s>` also for a text that begins with < -/
theorem quoteaddr_wrong2 : ¬QuoteaddrL (fun a => do let (_, d) ← parsed (← call "email.utils.parseaddr" [a.2]); if d = [] then do let t ← pctS a.1 a.2; return .str (angled t) else return .str (angled d)) := quoteaddr_wrong (st "<x") (adW "" "") (by decide +kernel)
/-- `startswith` without strip() -/
theorem quoteaddr_wrong3 : ¬QuoteaddrL (fun a => do let (n, d) ← parsed (← call "email.utils.parseaddr" [a.2]); if n = [] ∧ d = [] then textOr a.2 (fun t => return .str (if t.head? = some 60 then t else angled t)) (return a.2) else return .str (angled d)) := quoteaddr_wrong (st " <x") (adW "" "") (by decide +kernel)
/-- Only the address decides, and the name plays no part. -/
theorem quoteaddr_wrong4 : ¬QuoteaddrL (fun a => do let (_, d) ← parsed (← call "email.utils.parseaddr" [a.2]); if d = [] then return a.2 else return .str (angled d)) := quoteaddr_wrong (st "n") (adW "n" "") (by decide +kernel)
theorem quoteaddr_wrong5 : ¬QuoteaddrL (fun a => passes "Exception" (quoteaddrA a)) := quoteaddr_wrong .none (adW "" "") (by decide +kernel)
def stripW : World := slW [] [("email.utils.parseaddr", [.ok (V.list [st "", st ""])]), ("strip", [.ok (st "")]), ("str", [.ok (st "('a@b',)")])]
def plainQuote (f : Kinds × V → M T) (a : Kinds × V) : M V := do let (n, d) ← parsed (← call "email.utils.parseaddr" [a.2]); if n = [] ∧ d = [] then do if (← opens a.2) = true then return a.2 else do let t ← f a; return .str (angled t) else return .str (angled d)
/-- `'<' + str(a) + '>'` in the place of `'<%s>' % a`: one member of a tuple, and two -/
theorem quoteaddr_wrong6 : ¬QuoteaddrL (plainQuote fun a => strM a.2) := quoteaddr_wrong (.obj 7) stripW (by decide +kernel)
theorem quoteaddr_wrong7 : ¬QuoteaddrL (plainQuote fun a => strM a.2) := quoteaddr_wrong (.obj 8) stripW (by decide +kernel)
def AddrOnlyL (p : V → M V) : Prop := Obeys AddrOnlyAt p
theorem addrOnly_wrong {p : V → M V} (a : V) (w : World) (d : look [] (p a w s0) ≠ look [] (addrOnly a w s0)) : ¬AddrOnlyL p := not_obeys (f := addrOnly) (fun _ _ _ _ => addrOnly_iff) [] a w s0 d
theorem addrOnly_wrong1 : ¬AddrOnlyL (quoteaddr k0) := addrOnly_wrong (st "a@b") (adW "" "a@b") (by decide +kernel)
theorem addrOnly_wrong2 : ¬AddrOnlyL (fun a => do let (_, d) ← parsed (← call "email.utils.parseaddr" [a]); return .str d) := addrOnly_wrong (st "a@b") (adW "" "") (by decide +kernel)
theorem addrOnly_wrong3 : ¬AddrOnlyL (fun a => do let (_, d) ← parsed (← call "email.utils.parseaddr" [a]); if d = [] then return a else return .str d) := addrOnly_wrong (st "n") (adW "n" "") (by decide +kernel)
def QuotedataL (p : Kinds × V → M V) : Prop := Obeys (fun a => QuotedataAt a.1 a.2) p
def quotedataA (a : Kinds × V) : M V := quotedata a.1 a.2
theorem quotedata_wrong {p : Kinds × V → M V} (v : V) (d : look [] (p (k0, v) (slW []) s0) ≠ look [] (quotedataA (k0, v) (slW []) s0)) : ¬QuotedataL p := not_obeys (f := quotedataA) (fun _ _ _ _ => quotedata_iff) [] _ _ s0 d
/-- No line end is put right. -/
theorem quotedata_wrong1 : ¬QuotedataL (fun a => subT a.1 (dots true) a.2) := quotedata_wrong (st "a\n.") (by decide +kernel)
theorem quotedata_wrong2 : ¬QuotedataL (fun a => subT a.1 fixEols a.2) := quotedata_wrong (st "\n.") (by decide +kernel)
/-- The first line begins with a period, too. -/
theorem quotedata_wrong3 : ¬QuotedataL (fun a => subT a.1 (fun t => dots false (fixEols t)) a.2) := quotedata_wrong (st ".a") (by decide +kernel)
/-- The period is quoted before a lone \\r is a line end. -/
theorem quotedata_wrong4 : ¬QuotedataL (fun a => subT a.1 (fun t => fixEols (dots true t)) a.2) := quotedata_wrong (st "\r.") (by decide +kernel)
/-- Bytes are taken as a text. -/
theorem quotedata_wrong5 : ¬QuotedataL (fun a => match rawIn a.2 with | some t => return bytesV (dots true (fixEols t)) | none => quotedataA a) := quotedata_wrong (bytesV (cs ".")) (by decide +kernel)
def QuotePeriodsL (p : Kinds × V → M V) : Prop := Obeys (fun a => QuotePeriodsAt a.1 a.2) p
def quotePeriodsA (a : Kinds × V) : M V := quotePeriods a.1 a.2
/-- A memoryview is no message. -/
theorem quotePeriods_wrong5 : ¬QuotePeriodsL (fun a => quotePeriodsA ({ a.1 with buf := fun _ => none }, a.2)) := not_obeys (f := quotePeriodsA) (fun _ _ _ _ => quotePeriods_iff) [] (k1, .obj 6) (slW []) s0 (by decide +kernel)
theorem quotePeriods_wrong {p : Kinds × V → M V} (v : V) (d : look [] (p (k0, v) (slW []) s0) ≠ look [] (quotePeriodsA (k0, v) (slW []) s0)) : ¬QuotePeriodsL p := not_obeys (f := quotePeriodsA) (fun _ _ _ _ => quotePeriods_iff) [] _ _ s0 d
theorem quotePeriods_wrong1 : ¬QuotePeriodsL (fun a => match rawIn a.2 with | some t => return bytesV (dots false t) | none => quotePeriodsA a) := quotePeriods_wrong (bytesV (cs ".a")) (by decide +kernel)
/-- Each period, not only one that begins a line -/
theorem quotePeriods_wrong2 : ¬QuotePeriodsL (fun a => match rawIn a.2 with | some t => return bytesV (t.flatMap fun c => if c = 46 then [46, 46] else [c]) | none => quotePeriodsA a) := quotePeriods_wrong (bytesV (cs "a.")) (by decide +kernel)
theorem quotePeriods_wrong3 : ¬QuotePeriodsL (fun a => match a.2 with | .str t => return .str (dots true t) | _ => quotePeriodsA a) := quotePeriods_wrong (st ".") (by decide +kernel)
/-- A bytearray gives bytes. -/
theorem quotePeriods_wrong4 : ¬QuotePeriodsL (fun a => match rawIn a.2 with | some t => return rawV "bytearray" (dots true t) | none => quotePeriodsA a) := quotePeriods_wrong (rawV "bytearray" (cs ".")) (by decide +kernel)
def FixEolsL (p : Kinds × V → M V) : Prop := Obeys (fun a => FixEolsAt a.1 a.2) p
def fixEolsA (a : Kinds × V) : M V := fixEolsV a.1 a.2
theorem fixEols_wrong {p : Kinds × V → M V} (v : V) (d : look [] (p (k0, v) (slW []) s0) ≠ look [] (fixEolsA (k0, v) (slW []) s0)) : ¬FixEolsL p := not_obeys (f := fixEolsA) (fun _ _ _ _ => fixEolsV_iff) [] _ _ s0 d
/-- \\r\\n becomes \\r\\r\\n. -/
theorem fixEols_wrong1 : ¬FixEolsL (fun a => subT a.1 (fun t => t.flatMap fun c => if c = 10 then [13, 10] else [c]) a.2) := fixEols_wrong (st "\r\n") (by decide +kernel)
/-- A lone \\r stays. -/
theorem fixEols_wrong2 : ¬FixEolsL (fun a => match a.2 with | .str [13] => return st "\r" | _ => fixEolsA a) := fixEols_wrong (st "\r") (by decide +kernel)
theorem fixEols_wrong3 : ¬FixEolsL (fun a => passes "TypeError" (fixEolsA a)) := fixEols_wrong .none (by decide +kernel)

/-! ### __init__, __enter__, __exit__, close, quit -/
def InitL (p : V × InitArgs → M V) : Prop := Obeys SmtpInitAt p
theorem init_wrong {p : V × InitArgs → M V} (a w) (d : look [] (p a w s0) ≠ look [] (smtpInitA a w s0)) : ¬InitL p := not_obeys (f := smtpInitA) (fun _ _ _ _ => smtpInit_iff) [] a w s0 d
def host1 : V × InitArgs := (me1, { host := some (st "h") })
def bare1 : V × InitArgs := (me1, {})
def coW (c : Int) (f : String := "a.b") : World := slW [] [("connect", [rep c]), ("socket.getfqdn", [.ok (st f)]), ("socket.gethostbyname", [.ok (st "1.2")]), ("SMTPConnectError", [exn "SMTPConnectError"])]
/-- The default of port is 25. -/
theorem init_wrong1 : ¬InitL (fun a => smtpInitA (a.1, { a.2 with port := some (dflt a.2.port (.int 25)) })) := init_wrong host1 (coW 220) (by decide +kernel)
theorem init_wrong2 : ¬InitL (fun a => skip "close" (smtpInitA a)) := init_wrong host1 (coW 554) (by decide +kernel)
/-- Another code than 220 is no error. -/
theorem init_wrong3 : ¬InitL (fun a => altered id (faked (isFn "()") (rep 220) (smtpInitA a))) := init_wrong host1 (coW 554) (by decide +kernel)
/-- The address without [ ] -/
theorem init_wrong4 : ¬InitL (fun a => setAs "local_hostname" (st "1.2") (smtpInitA a)) := init_wrong bare1 (coW 220 "ab") (by decide +kernel)
/-- socket.gaierror goes on. -/
theorem init_wrong5 : ¬InitL (fun a => do let r ← smtpInitA a; if a.2.lh = none then do let _ ← call "socket.gethostbyname" [← call "socket.gethostname"]; return r else return r) :=
  init_wrong bare1 (slW [] [("socket.getfqdn", [.ok (st "ab")]), ("socket.gethostbyname", [oops "gaierror" ["OSError"]])]) (by decide +kernel)
/-- source_address is not kept. -/
theorem init_wrong6 : ¬InitL (fun a => smtpInitA (a.1, { a.2 with src := none })) := init_wrong (me1, { src := some (.int 5) }) (coW 220) (by decide +kernel)
/-- The body gives self. -/
def EnterL (p : V → M V) : Prop := ∀ o w s, p o w s = (.ok o, s)
theorem enter_law : EnterL smtpEnter := fun _ _ _ => rfl
theorem enter_wrong1 : ¬EnterL (fun _ => return .none) := fun L => absurd (congrArg (look []) (L me1 (slW []) s0)) (by decide +kernel)
theorem enter_wrong2 : ¬EnterL (fun o => do let _ ← meth o "ehlo"; return o) := fun L => absurd (congrArg (look []) (L me1 (slW []) s0)) (by decide +kernel)
theorem enter_wrong3 : ¬EnterL (fun o => call "copy.copy" [o]) := fun L => absurd (congrArg (look []) (L me1 (slW []) s0)) (by decide +kernel)
def ExitL (p : V × List V → M V) : Prop := Obeys SmtpExitAt p
theorem exit_wrong {p : V × List V → M V} (w) (d : look [] (p (me1, []) w s0) ≠ look [] (smtpExitA (me1, []) w s0)) : ¬ExitL p := not_obeys (f := smtpExitA) (fun _ _ _ _ => smtpExit_iff) [] _ w s0 d
def quW (a : A) : World := slW [] [("docmd", [a]), ("SMTPResponseException", [exn "SMTPResponseException"])]
theorem exit_wrong1 : ¬ExitL (fun a => skip "close" (smtpExitA a)) := exit_wrong (quW (rep 221)) (by decide +kernel)
/-- A lost connection is an error. -/
theorem exit_wrong2 : ¬ExitL (fun a => finalM (do let (c, m) ← replyM (← meth a.1 "docmd" [st "QUIT"]); if c ≠ 221 then raiseC "SMTPResponseException" [.int c, m] else return .none) (meth a.1 "close")) := exit_wrong (quW gone') (by decide +kernel)
/-- 250 is taken as well. -/
theorem exit_wrong3 : ¬ExitL (fun a => passes "SMTPResponseException" (smtpExitA a)) := exit_wrong (quW (rep 250)) (by decide +kernel)
/-- The connection stays open when an exception comes. -/
theorem exit_wrong4 : ¬ExitL (fun a => do let _ ← exitTry a.1; meth a.1 "close") := exit_wrong (quW ose) (by decide +kernel)
def CloseL (p : V → M V) : Prop := Obeys SmtpCloseAt p
theorem close_wrong {p : V → M V} (w) (d : look [] (p me1 w s0) ≠ look [] (smtpClose me1 w s0)) : ¬CloseL p := not_obeys (f := smtpClose) (fun _ _ _ _ => smtpClose_iff) [] _ w s0 d
/-- The socket stays open when the closing of the file fails. -/
theorem close_wrong1 : ¬CloseL (fun o => do let _ ← dropM o "file"; dropM o "sock") := close_wrong (slW [] [("close", [ose, ok])]) (by decide +kernel)
theorem close_wrong2 : ¬CloseL (fun o => noSet "sock" (smtpClose o)) := close_wrong (slW []) (by decide +kernel)
theorem close_wrong3 : ¬CloseL (fun o => dropM o "sock") := close_wrong (slW []) (by decide +kernel)
/-- An exception of file.close() is not raised. -/
theorem close_wrong4 : ¬CloseL (fun o => passes "OSError" (smtpClose o)) := close_wrong (slW [] [("close", [ose, ok])]) (by decide +kernel)
def QuitL (p : V → M V) : Prop := Obeys QuitAt p
theorem quit_wrong {p : V → M V} (d : look [] (p me1 (quW (rep 221)) s0) ≠ look [] (quitM me1 (quW (rep 221)) s0)) : ¬QuitL p := not_obeys (f := quitM) (fun _ _ _ _ => quit_iff) [] _ _ s0 d
theorem quit_wrong1 : ¬QuitL (fun o => lost (quitM o)) := quit_wrong (by decide +kernel)
theorem quit_wrong2 : ¬QuitL (fun o => skip "close" (quitM o)) := quit_wrong (by decide +kernel)
theorem quit_wrong3 : ¬QuitL (fun o => setAs "does_esmtp" (.bool true) (quitM o)) := quit_wrong (by decide +kernel)
theorem quit_wrong4 : ¬QuitL (fun o => noSet "helo_resp" (quitM o)) := quit_wrong (by decide +kernel)

/-! ### set_debuglevel, _print_debug, _get_socket, connect -/
def SetDebugL (p : V × V → M V) : Prop := Obeys (fun a => SetDebugAt a.1 a.2) p
def setDebugA (a : V × V) : M V := setDebug a.1 a.2
theorem setDebug_wrong {p : V × V → M V} (d : look [] (p (me1, .int 2) (slW []) s0) ≠ look [] (setDebugA (me1, .int 2) (slW []) s0)) : ¬SetDebugL p := not_obeys (f := setDebugA) (fun _ _ _ _ => setDebug_iff) [] _ _ s0 d
theorem setDebug_wrong1 : ¬SetDebugL (fun a => do let b ← truthM a.2; setDebug a.1 (.bool b)) := setDebug_wrong (by decide +kernel)
theorem setDebug_wrong2 : ¬SetDebugL (fun _ => return .none) := setDebug_wrong (by decide +kernel)
theorem setDebug_wrong3 : ¬SetDebugL (fun a => do let _ ← setDebugA a; return a.2) := setDebug_wrong (by decide +kernel)
def PrintDebugL (p : V × List V → M V) : Prop := Obeys (fun a => PrintDebugAt a.1 a.2) p
def printDebugA (a : V × List V) : M V := printDebug a.1 a.2
theorem printDebug_wrong {p : V × List V → M V} (n : Int) (d : look [] (p (me1, [st "x"]) (slW [("debuglevel", .ok (.int n))]) s0) ≠ look [] (printDebugA (me1, [st "x"]) (slW [("debuglevel", .ok (.int n))]) s0)) : ¬PrintDebugL p := not_obeys (f := printDebugA) (fun _ _ _ _ => printDebug_iff) [] _ _ s0 d
/-- The time is printed at level 1 already. -/
theorem printDebug_wrong1 : ¬PrintDebugL (fun a => do if (← overM (← readP a.1 "debuglevel") 0) = true then do let t ← meth (← call "datetime.datetime.now") "time"; let _ ← call "print" (t :: a.2) [(cs "file", cls "sys.stderr")]; return .none else return .none) := printDebug_wrong 1 (by decide +kernel)
theorem printDebug_wrong2 : ¬PrintDebugL (fun a => noKw "print" (printDebugA a)) := printDebug_wrong 1 (by decide +kernel)
theorem printDebug_wrong3 : ¬PrintDebugL (fun a => reArg "print" (List.drop 1) (printDebugA a)) := printDebug_wrong 2 (by decide +kernel)
def GetSocketL (p : V × V × V × V → M V) : Prop := Obeys (fun a => GetSocketAt a.1 a.2.1 a.2.2.1 a.2.2.2) p
def getSocketA (a : V × V × V × V) : M V := getSocket a.1 a.2.1 a.2.2.1 a.2.2.2
theorem getSocket_wrong {p : V × V × V × V → M V} (t : V) (w) (d : look [] (p (me1, st "h", .int 25, t) w s0) ≠ look [] (getSocketA (me1, st "h", .int 25, t) w s0)) : ¬GetSocketL p := not_obeys (f := getSocketA) (fun _ _ _ _ => getSocket_iff) [] _ w s0 d
def dbW (n : Int) (r : List (String × List A) := []) : World := slW [("debuglevel", .ok (.int n)), ("source_address", .ok (st "s"))] r
/-- timeout=0 is taken. -/
theorem getSocket_wrong1 : ¬GetSocketL (fun a => do if (← overM (← readP a.1 "debuglevel") 0) = true then getSocketA a else openSock a.1 a.2.1 a.2.2.1 a.2.2.2) := getSocket_wrong (.int 0) (dbW 0) (by decide +kernel)
theorem getSocket_wrong2 : ¬GetSocketL (fun a => reArg "socket.create_connection" (List.take 2) (getSocketA a)) := getSocket_wrong (.int 5) (dbW 0) (by decide +kernel)
theorem getSocket_wrong3 : ¬GetSocketL (fun a => skip "_print_debug" (getSocketA a)) := getSocket_wrong (.int 5) (dbW 1) (by decide +kernel)
/-- None is refused like 0. -/
theorem getSocket_wrong4 : ¬GetSocketL (fun a => do if (← truthM a.2.2.2) = false then raise blockX else getSocketA a) := getSocket_wrong .none (dbW 0) (by decide +kernel)
def ConnectL (p : ConnArgs → M V) : Prop := Obeys ConnectAt p
theorem connect_wrong {p : ConnArgs → M V} (a w) (d : look [] (p a w s0) ≠ look [] (connectA a w s0)) : ¬ConnectL p := not_obeys (f := connectA) (fun _ _ _ _ => connect_iff) [] a w s0 d
def cnW (n : A := .ok (.int 26)) (l : Int := 0) : World := slW [("debuglevel", .ok (.int l)), ("default_port", .ok (.int 25)), ("timeout", .ok (.int 9))] [("getreply", [rep 220]), ("int", [n])]
def cnA (h : String) : ConnArgs := (me1, some (cs h), none, none)
/-- The port of "h:26" is not taken off. -/
theorem connect_wrong1 : ¬ConnectL (fun a => connectTo a.1 (dflt a.2.1 (cs "localhost")) (dflt a.2.2.1 (.int 0))) := connect_wrong (cnA "h:26") cnW (by decide +kernel)
/-- The last colon of an IPv6 address begins the port, too. -/
theorem connect_wrong2 : ¬ConnectL (fun a => match a.2.1 with | some [58, 58, 49] => do let p ← call "int" [st "1"]; connectTo a.1 (cs ":") p | _ => connectA a) := connect_wrong (cnA "::1") cnW (by decide +kernel)
/-- The ValueError of int() goes on. -/
theorem connect_wrong3 : ¬ConnectL (fun a => do let r ← tryE (connectA a) ["OSError"]; match r with | .inr v => return v | .inl _ => raise (builtinX "ValueError" [] (cs "x"))) := connect_wrong (cnA "h:x") (cnW (oops "ValueError")) (by decide +kernel)
theorem connect_wrong4 : ¬ConnectL (fun a => connectA (a.1, a.2.1, a.2.2.1, none)) := connect_wrong (me1, none, none, some (st "s")) cnW (by decide +kernel)
theorem connect_wrong5 : ¬ConnectL (fun a => giving "_get_socket" (List.take 2) (connectA a)) := connect_wrong (cnA "h") cnW (by decide +kernel)
theorem connect_wrong6 : ¬ConnectL (fun a => connectA (a.1, some (dflt a.2.1 []), a.2.2)) := connect_wrong (me1, none, none, none) cnW (by decide +kernel)
theorem connect_wrong7 : ¬ConnectL (fun a => skip "_print_debug" (connectA a)) := connect_wrong (cnA "h") (cnW ok 1) (by decide +kernel)

/-! ### send, putcmd, docmd, getreply -/
def SendL (p : Kinds × V × V → M V) : Prop := Obeys (fun a => SendAt a.1 a.2.1 a.2.2) p
def sendA (a : Kinds × V × V) : M V := sendM a.1 a.2.1 a.2.2
theorem send_wrong {p : Kinds × V × V → M V} (v w) (d : look [] (p (k1, me1, v) w s0) ≠ look [] (sendA (k1, me1, v) w s0)) : ¬SendL p := not_obeys (f := sendA) (fun _ _ _ _ => send_iff) [] _ w s0 d
def seW (k : A) (e : String) (r : A) : World := slW [("debuglevel", .ok (.int 0)), ("sock", k), ("command_encoding", .ok (st e))] [("sendall", [r])]
/-- The text is sent in utf-8 in each case. -/
theorem send_wrong1 : ¬SendL (fun a => do match a.2.2 with | .str t => do let r ← encodeM (st "utf-8") t; sendA (a.1, a.2.1, bytesV r) | _ => sendA a) := send_wrong (st "é") (seW (o 5) "ascii" ok) (by decide +kernel)
theorem send_wrong2 : ¬SendL (fun a => passes "SMTPServerDisconnected" (sendA a)) := send_wrong (st "a") (seW ok "ascii" ok) (by decide +kernel)
theorem send_wrong3 : ¬SendL (fun a => skip "close" (sendA a)) := send_wrong (st "a") (seW (o 5) "ascii" ose) (by decide +kernel)
theorem send_wrong4 : ¬SendL (fun a => retold (fun _ => cs "x") (sendA a)) := send_wrong (st "a") (seW (o 5) "ascii" ose) (by decide +kernel)
/-- `if type(s) is str`: a text of a subclass of str goes to the socket as it is. -/
theorem send_wrong5 : ¬SendL (fun a => sendA (k0, a.2)) := send_wrong (.obj 9) (seW (o 5) "utf-8" ok) (by decide +kernel)
def PutcmdL (p : V × T × Option V → M V) : Prop := Obeys PutcmdAt p
theorem putcmd_wrong {p : V × T × Option V → M V} (c : String) (a : Option V) (d : look [] (p (me1, cs c, a) (slW []) s0) ≠ look [] (putcmdA (me1, cs c, a) (slW []) s0)) : ¬PutcmdL p := not_obeys (f := putcmdA) (fun _ _ _ _ => putcmd_iff) [] _ _ s0 d
theorem putcmd_wrong1 : ¬PutcmdL (fun a => do let t ← fmtM (dflt a.2.2 (st "")); let _ ← meth a.1 "send" [.str (a.2.1 ++ 32 :: (t ++ [13, 10]))]; return .none) := putcmd_wrong "x" none (by decide +kernel)
/-- No newline is looked for. -/
theorem putcmd_wrong2 : ¬PutcmdL (fun a => do let t ← fmtM (dflt a.2.2 (st "")); let _ ← meth a.1 "send" [.str (a.2.1 ++ 32 :: (t ++ [13, 10]))]; return .none) := putcmd_wrong "x" (some (st "a\nb")) (by decide +kernel)
theorem putcmd_wrong3 : ¬PutcmdL (fun a => giving "send" (fun _ => [.str a.2.1]) (putcmdA a)) := putcmd_wrong "x" none (by decide +kernel)
/-- The text of the error with the line end as it is -/
theorem putcmd_wrong4 : ¬PutcmdL (fun a => retold (fun _ => cs "command and arguments contain prohibited newline characters: x\n") (putcmdA a)) := putcmd_wrong "x\n" none (by decide +kernel)
def DocmdL (p : V × V × Option V → M V) : Prop := Obeys DocmdAt p
theorem docmd_wrong {p : V × V × Option V → M V} (a : Option V) (d : look [] (p (me1, st "x", a) (slW [] [("getreply", [rep 250])]) s0) ≠ look [] (docmdA (me1, st "x", a) (slW [] [("getreply", [rep 250])]) s0)) : ¬DocmdL p := not_obeys (f := docmdA) (fun _ _ _ _ => docmd_iff) [] _ _ s0 d
theorem docmd_wrong1 : ¬DocmdL (fun a => docmdA (a.1, a.2.1, none)) := docmd_wrong (some (st "a")) (by decide +kernel)
theorem docmd_wrong2 : ¬DocmdL (fun a => docmdA (a.1, a.2.1, some (dflt a.2.2 .none))) := docmd_wrong none (by decide +kernel)
theorem docmd_wrong3 : ¬DocmdL (fun a => lost (docmdA a)) := docmd_wrong none (by decide +kernel)
/-- p n is getreply with n steps at most. -/
def GetreplyL (p : Nat → V → World → S → Option (R V)) : Prop := ∀ o, LoopFrom (fun w => ReplyAt o w) none fun n => p n o
def getreplyN (n : Nat) (o : V) : World → S → Option (R V) := loopM (replyStep o) n none
theorem getreply_law : GetreplyL getreplyN := fun o => loop_from (fun w a s y => reply_step_iff w a s y) none
theorem getreply_wrong {p : Nat → V → World → S → Option (R V)} (w : World) (d : (p 5 me1 w s0).map (look []) ≠ (getreplyN 5 me1 w s0).map (look [])) (h : (p 5 me1 w s0).isSome = true) (g : (getreplyN 5 me1 w s0).isSome = true) : ¬GetreplyL p := fun L => by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h; obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 g
  refine d ?_; rw [hy, hz, runs_one (fun a s x y h1 h2 => by rw [(reply_step_iff w a s x).1 h1, (reply_step_iff w a s y).1 h2]) ((L me1 w s0 y).1 5 hy) ((getreply_law me1 w s0 z).1 5 hz)]
def by' (s : String) : A := .ok (bytesV (cs s))
def grW (l : List A) (c : List A) : World := slW [("debuglevel", .ok (.int 0)), ("file", o 7)] [("readline", l), ("int", c), ("SMTPResponseException", [exn "SMTPResponseException"])]
def grN (f : V → M (Option (List T) ⊕ V) → M (Option (List T) ⊕ V)) (n : Nat) (o : V) : World → S → Option (R V) := loopM (fun a => f o (replyStep o a)) n none
/-- The reading ends with the first line. -/
theorem getreply_wrong1 : ¬GetreplyL (fun n o => loopM (fun a => match a with | some (x :: l) => replyEnd o (.int 250) (x :: l) | a => replyStep o a) n none) := getreply_wrong (grW [by' "250-a\n", by' "250 b\n"] [.ok (.int 250)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem getreply_wrong2 : ¬GetreplyL (fun n o w s => (getreplyN n o w s).map fun r => match r with | (.ok (.cons c _), s) => (.ok (V.list [c, bytesV (cs "a b")]), s) | r => r) := getreply_wrong (grW [by' "250-a\n", by' "250 b\n"] [.ok (.int 250)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- A code that is no number is an error. -/
theorem getreply_wrong3 : ¬GetreplyL (fun n o w s => (getreplyN n o w s).map fun r => match r with | (.ok (.cons (.int (-1)) _), s) => (.error (builtinX "ValueError" []), s) | r => r) := getreply_wrong (grW [by' "xyz-a\n"] [oops "ValueError"]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem getreply_wrong4 : ¬GetreplyL (grN fun _ m => skip "close" m) := getreply_wrong (grW [by' ""] []) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem getreply_wrong5 : ¬GetreplyL (grN fun _ m => giving "readline" (fun _ => []) m) := getreply_wrong (grW [by' "250 a"] [.ok (.int 250)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- An OSError of the socket goes on as it is. -/
theorem getreply_wrong6 : ¬GetreplyL (fun n o w s => (getreplyN n o w s).map fun r => match r with | (.error _, s) => (.error (builtinX "OSError" [] (cs "x")), s) | r => r) := getreply_wrong (grW [ose] []) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl
