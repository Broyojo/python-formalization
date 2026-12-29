import PyLean.TextLibs.Sl.Wrong

/-! Lib/smtplib.py: the laws of the commands as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### helo, ehlo, has_extn, help -/
def nm (n : Option String) : V × Option V := (me1, n.map st)
def HeloL (p : V × Option V → M V) : Prop := Obeys HeloAt p
theorem helo_wrong {p : V × Option V → M V} (n) (d : look [] (p (nm n) (slW [("local_hostname", .ok (st "lh"))] [("getreply", [rep 250])]) s0) ≠ look [] (heloA (nm n) (slW [("local_hostname", .ok (st "lh"))] [("getreply", [rep 250])]) s0)) : ¬HeloL p := not_obeys (f := heloA) (fun _ _ _ _ => helo_iff) [] _ _ s0 d
/-- An empty name is sent as it is. -/
theorem helo_wrong1 : ¬HeloL (fun a => giving "putcmd" (fun _ => [st "helo", dflt a.2 (st "")]) (heloA a)) := helo_wrong none (by decide +kernel)
theorem helo_wrong2 : ¬HeloL (fun a => heloA (a.1, none)) := helo_wrong (some "n") (by decide +kernel)
theorem helo_wrong3 : ¬HeloL (fun a => noSet "helo_resp" (heloA a)) := helo_wrong none (by decide +kernel)
theorem helo_wrong4 : ¬HeloL (fun a => giving "putcmd" (fun l => st "HELO" :: l.drop 1) (heloA a)) := helo_wrong none (by decide +kernel)
theorem helo_wrong5 : ¬HeloL (fun a => lost (heloA a)) := helo_wrong none (by decide +kernel)
def EhloL (p : V × Option V → M V) : Prop := Obeys EhloAt p
def ehW (c : Int) (m : String) (l : A := .ok (.int 1)) : World := slW [("local_hostname", .ok (st "lh")), ("ehlo_msg", .ok (st "ehlo")), ("ehlo_resp", .ok (bytesV (cs m))), ("esmtp_features", .ok (.dict .nil))] [("getreply", [rep c (bytesV (cs m))]), ("get", [.ok (st "")]), ("len", [l])]
theorem ehlo_wrong {p : V × Option V → M V} (n w) (d : look [] (p (nm n) w s0) ≠ look [] (ehloA (nm n) w s0)) : ¬EhloL p := not_obeys (f := ehloA) (fun _ _ _ _ => ehlo_iff) [] _ w s0 d
/-- An empty answer with the code -1 is no lost connection. -/
theorem ehlo_wrong1 : ¬EhloL (fun a => do let e ← newM 0 (.dict .nil); let _ ← setV a.1 "esmtp_features" e; let _ ← greet a.1 (readP a.1 "ehlo_msg") (dflt a.2 (st "")); let (c, m) ← replyM (← meth a.1 "getreply"); ehloRest a.1 c m) := ehlo_wrong none (ehW (-1) "") (by decide +kernel)
theorem ehlo_wrong2 : ¬EhloL (fun a => skip "close" (ehloA a)) := ehlo_wrong none (ehW (-1) "") (by decide +kernel)
/-- The first line of the answer is a feature, too. -/
theorem ehlo_wrong3 : ¬EhloL (fun a => do let r ← ehloA a; let _ ← lineM a.1 (cs "SIZE 5"); return r) := ehlo_wrong none (ehW 250 "SIZE 5") (by decide +kernel)
theorem ehlo_wrong4 : ¬EhloL (fun a => setAs "esmtp_features" .none (ehloA a)) := ehlo_wrong none (ehW 250 "a") (by decide +kernel)
theorem ehlo_wrong5 : ¬EhloL (fun a => noSet "does_esmtp" (ehloA a)) := ehlo_wrong none (ehW 250 "a") (by decide +kernel)
/-- Another code than 250 is taken. -/
theorem ehlo_wrong6 : ¬EhloL (fun a => do let r ← ehloA a; let _ ← setV a.1 "does_esmtp" (.bool true); return r) := ehlo_wrong none (ehW 500 "a") (by decide +kernel)
theorem ehlo_wrong7 : ¬EhloL (fun a => ehloA (a.1, none)) := ehlo_wrong (some "n") (ehW 500 "a") (by decide +kernel)
def HasExtnL (p : V × V → M V) : Prop := Obeys (fun a => HasExtnAt a.1 a.2) p
def hasExtnA (a : V × V) : M V := hasExtn a.1 a.2
def hxW (b : A) : World := slW [("esmtp_features", o 5), ("ehlo_resp", o 6)] [("in", [b])]
theorem hasExtn_wrong {p : V × V → M V} (t : String) (b : A) (d : look [] (p (me1, st t) (hxW b) s0) ≠ look [] (hasExtnA (me1, st t) (hxW b) s0)) : ¬HasExtnL p := not_obeys (f := hasExtnA) (fun _ _ _ _ => hasExtn_iff) [] _ _ s0 d
/-- The name as it is written -/
theorem hasExtn_wrong1 : ¬HasExtnL (fun a => do let d ← readP a.1 "esmtp_features"; return .bool (← inM a.2 d)) := hasExtn_wrong "SIZE" yes (by decide +kernel)
theorem hasExtn_wrong2 : ¬HasExtnL (fun a => do let _ ← hasExtnA a; return .bool true) := hasExtn_wrong "help" no (by decide +kernel)
/-- The value of the feature in the place of True -/
theorem hasExtn_wrong3 : ¬HasExtnL (fun a => do let r ← hasExtnA a; if r = .bool true then return st "5" else return r) := hasExtn_wrong "size" yes (by decide +kernel)
theorem hasExtn_wrong4 : ¬HasExtnL (fun a => attrAs "esmtp_features" "ehlo_resp" (hasExtnA a)) := hasExtn_wrong "size" yes (by decide +kernel)
def HelpL (p : V × Option V → M V) : Prop := Obeys HelpAt p
theorem help_wrong {p : V × Option V → M V} (n) (d : look [] (p (nm n) (slW [] [("getreply", [rep 214])]) s0) ≠ look [] (helpA (nm n) (slW [] [("getreply", [rep 214])]) s0)) : ¬HelpL p := not_obeys (f := helpA) (fun _ _ _ _ => help_iff) [] _ _ s0 d
theorem help_wrong1 : ¬HelpL (fun a => meth a.1 "docmd" [st "help", dflt a.2 (st "")]) := help_wrong none (by decide +kernel)
theorem help_wrong2 : ¬HelpL (fun a => helpA (a.1, none)) := help_wrong (some "x") (by decide +kernel)
theorem help_wrong3 : ¬HelpL (fun a => do let _ ← meth a.1 "putcmd" [st "help", dflt a.2 (st "")]; meth a.1 "getreply") := help_wrong none (by decide +kernel)
theorem help_wrong4 : ¬HelpL (fun a => helpA (a.1, some (dflt a.2 .none))) := help_wrong none (by decide +kernel)

/-! ### rset, _rset, noop -/
def RsetL (p : V → M V) : Prop := Obeys RsetAt p
theorem rset_wrong {p : V → M V} (d : look [] (p me1 (slW [] [("docmd", [rep 250])]) s0) ≠ look [] (rsetM me1 (slW [] [("docmd", [rep 250])]) s0)) : ¬RsetL p := not_obeys (f := rsetM) (fun _ _ _ _ => rset_iff) [] _ _ s0 d
theorem rset_wrong1 : ¬RsetL (fun o => meth o "docmd" [st "rset"]) := rset_wrong (by decide +kernel)
theorem rset_wrong2 : ¬RsetL (fun o => setAs "command_encoding" (st "utf-8") (rsetM o)) := rset_wrong (by decide +kernel)
theorem rset_wrong3 : ¬RsetL (fun o => lost (rsetM o)) := rset_wrong (by decide +kernel)
def RsetSafeL (p : V → M V) : Prop := Obeys RsetSafeAt p
theorem rsetSafe_wrong {p : V → M V} (a : A) (d : look [] (p me1 (slW [] [("rset", [a])]) s0) ≠ look [] (rsetSafe me1 (slW [] [("rset", [a])]) s0)) : ¬RsetSafeL p := not_obeys (f := rsetSafe) (fun _ _ _ _ => rsetSafe_iff) [] _ _ s0 d
theorem rsetSafe_wrong1 : ¬RsetSafeL (fun o => meth o "rset") := rsetSafe_wrong (rep 250) (by decide +kernel)
theorem rsetSafe_wrong2 : ¬RsetSafeL (fun o => lost (meth o "rset")) := rsetSafe_wrong gone' (by decide +kernel)
/-- Each OSError is passed over. -/
theorem rsetSafe_wrong3 : ¬RsetSafeL (fun o => passes "OSError" (lost (meth o "rset"))) := rsetSafe_wrong ose (by decide +kernel)
def NoopL (p : V → M V) : Prop := Obeys NoopAt p
theorem noop_wrong {p : V → M V} (d : look [] (p me1 (slW [] [("docmd", [rep 250])]) s0) ≠ look [] (noop me1 (slW [] [("docmd", [rep 250])]) s0)) : ¬NoopL p := not_obeys (f := noop) (fun _ _ _ _ => noop_iff) [] _ _ s0 d
theorem noop_wrong1 : ¬NoopL (fun o => meth o "docmd" [st "rset"]) := noop_wrong (by decide +kernel)
theorem noop_wrong2 : ¬NoopL (fun o => lost (noop o)) := noop_wrong (by decide +kernel)
theorem noop_wrong3 : ¬NoopL (fun o => meth o "docmd" [st "noop", st ""]) := noop_wrong (by decide +kernel)

/-! ### mail, rcpt, data -/
def mlW (h : A := yes) (es : V := .bool true) : World := slW [("does_esmtp", .ok es)] [("has_extn", [h]), ("getreply", [rep 250]), ("email.utils.parseaddr", [.ok (V.list [st "", st "a@b"])])]
def mlA (l : Option (List V)) (a : V := st "a@b") : MailArgs := (k1, me1, a, l.map V.list)
def MailL (p : MailArgs → M V) : Prop := Obeys MailAt p
theorem mail_wrong {p : MailArgs → M V} (l w) (d : look [] (p (mlA l) w s0) ≠ look [] (mailA (mlA l) w s0)) : ¬MailL p := not_obeys (f := mailA) (fun _ _ _ _ => mail_iff) [] _ w s0 d
theorem mail_wrong1 : ¬MailL (fun a => mailA (a.1, a.2.1, a.2.2.1, none)) := mail_wrong (some [st "size=5"]) mlW (by decide +kernel)
/-- The options are sent to a server without ESMTP. -/
theorem mail_wrong2 : ¬MailL (fun a => do let t ← optText a.1 (dflt a.2.2.2 .nil); putAddr a.1 a.2.1 "mail" "from:" a.2.2.1 t) := mail_wrong (some [st "size=5"]) (mlW yes (.bool false)) (by decide +kernel)
theorem mail_wrong3 : ¬MailL (fun a => faked (fun c => decide (target c = cs "has_extn")) yes (mailA a)) := mail_wrong (some [st "SMTPUTF8"]) (mlW no) (by decide +kernel)
theorem mail_wrong4 : ¬MailL (fun a => noSet "command_encoding" (mailA a)) := mail_wrong (some [st "SMTPUTF8"]) mlW (by decide +kernel)
theorem mail_wrong5 : ¬MailL (fun a => rcptA a) := mail_wrong none mlW (by decide +kernel)
theorem mail_wrong6 : ¬MailL (fun a => lost (mailA a)) := mail_wrong none mlW (by decide +kernel)
/-- `"from:%s" % quoteaddr(sender)` with str(sender) in it, for a sender that is a tuple of one member -/
theorem mail_wrong7 : ¬MailL (fun a => mailA (k0, a.2)) := not_obeys (f := mailA) (fun _ _ _ _ => mail_iff) [] (mlA none (.obj 7)) stripW s0 (by decide +kernel)
def RcptL (p : MailArgs → M V) : Prop := Obeys RcptAt p
theorem rcpt_wrong {p : MailArgs → M V} (l w) (d : look [] (p (mlA l) w s0) ≠ look [] (rcptA (mlA l) w s0)) : ¬RcptL p := not_obeys (f := rcptA) (fun _ _ _ _ => rcpt_iff) [] _ w s0 d
theorem rcpt_wrong1 : ¬RcptL (fun a => rcptA (a.1, a.2.1, a.2.2.1, none)) := rcpt_wrong (some [st "notify=never"]) mlW (by decide +kernel)
theorem rcpt_wrong2 : ¬RcptL (fun a => do let t ← optText a.1 (dflt a.2.2.2 .nil); putAddr a.1 a.2.1 "rcpt" "to:" a.2.2.1 t) := rcpt_wrong (some [st "notify=never"]) (mlW yes (.bool false)) (by decide +kernel)
theorem rcpt_wrong3 : ¬RcptL (fun a => mailA a) := rcpt_wrong none mlW (by decide +kernel)
theorem rcpt_wrong4 : ¬RcptL (fun a => lost (rcptA a)) := rcpt_wrong none mlW (by decide +kernel)
theorem rcpt_wrong5 : ¬RcptL (fun a => rcptA (k0, a.2)) := not_obeys (f := rcptA) (fun _ _ _ _ => rcpt_iff) [] (mlA none (.obj 7)) stripW s0 (by decide +kernel)
def DataL (p : Kinds × V × V → M V) : Prop := Obeys DataAt p
def daW (c : Int) : World := slW [("debuglevel", .ok (.int 0))] [("getreply", [rep c, rep 250]), ("SMTPDataError", [exn "SMTPDataError"])]
theorem data_wrong {p : Kinds × V × V → M V} (c : Int) (m : V) (d : look [] (p (k1, me1, m) (daW c) s0) ≠ look [] (dataM (k1, me1, m) (daW c) s0)) : ¬DataL p := not_obeys (f := dataM) (fun _ _ _ _ => data_iff) [] _ _ s0 d
/-- The periods are not quoted. -/
theorem data_wrong1 : ¬DataL (fun a => giving "send" (fun _ => [bytesV (cs ".\r\n.\r\n")]) (dataM a)) := data_wrong 354 (st ".\n") (by decide +kernel)
/-- A line end is put behind each message. -/
theorem data_wrong2 : ¬DataL (fun a => giving "send" (fun _ => [bytesV (cs "a\r\n\r\n.\r\n")]) (dataM a)) := data_wrong 354 (st "a\r\n") (by decide +kernel)
theorem data_wrong3 : ¬DataL (fun a => faked (fun c => decide (target c = cs "getreply")) (rep 354) (dataM a)) := data_wrong 550 (st "a") (by decide +kernel)
/-- Line ends of bytes are put right, too. -/
theorem data_wrong4 : ¬DataL (fun a => match rawIn a.2.2 with | some t => dataM (a.1, a.2.1, bytesV (fixEols t)) | none => dataM a) := data_wrong 354 (bytesV (cs "a\nb")) (by decide +kernel)
theorem data_wrong5 : ¬DataL (fun a => lost (dataM a)) := data_wrong 354 (st "a") (by decide +kernel)
theorem data_wrong6 : ¬DataL (fun a => passes "UnicodeEncodeError" (dataM a)) := data_wrong 354 (st "é") (by decide +kernel)
/-- A memoryview is a TypeError. -/
theorem data_wrong7 : ¬DataL (fun a => dataM ({ a.1 with buf := fun _ => none }, a.2)) := data_wrong 354 (.obj 6) (by decide +kernel)

/-! ### verify, expn, ehlo_or_helo_if_needed -/
def VerifyL (cmd : String) (p : V × V → M V) : Prop := Obeys (fun a => VerifyAt cmd a.1 a.2) p
def verifyA (cmd : String) (a : V × V) : M V := verifyM cmd a.1 a.2
theorem verify_wrong {cmd : String} {p : V × V → M V} (d : look [] (p (me1, st "a@b") mlW s0) ≠ look [] (verifyA cmd (me1, st "a@b") mlW s0)) : ¬VerifyL cmd p := not_obeys (f := verifyA cmd) (fun _ _ _ _ => verify_iff) [] _ _ s0 d
theorem verify_wrong1 : ¬VerifyL "vrfy" (verifyA "expn") := verify_wrong (by decide +kernel)
theorem verify_wrong2 : ¬VerifyL "vrfy" (fun a => do let p ← readP a.1 "putcmd"; let q ← quoteaddr k0 a.2; let _ ← callV p [st "vrfy", q]; meth a.1 "getreply") := verify_wrong (by decide +kernel)
theorem verify_wrong3 : ¬VerifyL "vrfy" (fun a => lost (verifyA "vrfy" a)) := verify_wrong (by decide +kernel)
theorem expn_wrong1 : ¬VerifyL "expn" (verifyA "vrfy") := verify_wrong (by decide +kernel)
theorem expn_wrong2 : ¬VerifyL "expn" (fun a => do let p ← readP a.1 "putcmd"; let q ← quoteaddr k0 a.2; let _ ← callV p [st "expn", q]; meth a.1 "getreply") := verify_wrong (by decide +kernel)
theorem expn_wrong3 : ¬VerifyL "expn" (fun a => lost (verifyA "expn" a)) := verify_wrong (by decide +kernel)
def IfNeededL (p : V → M V) : Prop := Obeys IfNeededAt p
def inW (h e : V) (a b : Int) : World := slW [("helo_resp", .ok h), ("ehlo_resp", .ok e)] [("ehlo", [rep a]), ("helo", [rep b]), ("SMTPHeloError", [exn "SMTPHeloError"])]
theorem ifNeeded_wrong {p : V → M V} (w) (d : look [] (p me1 w s0) ≠ look [] (ifNeeded me1 w s0)) : ¬IfNeededL p := not_obeys (f := ifNeeded) (fun _ _ _ _ => ifNeeded_iff) [] _ w s0 d
/-- ehlo is sent again behind a helo. -/
theorem ifNeeded_wrong1 : ¬IfNeededL (fun o => faked (isAttr "helo_resp") ok (ifNeeded o)) := ifNeeded_wrong (inW (st "x") .none 250 250) (by decide +kernel)
theorem ifNeeded_wrong2 : ¬IfNeededL (fun o => faked (fun c => decide (target c = cs "ehlo")) (rep 250) (ifNeeded o)) := ifNeeded_wrong (inW .none .none 500 250) (by decide +kernel)
theorem ifNeeded_wrong3 : ¬IfNeededL (fun o => faked (fun c => decide (target c = cs "helo")) (rep 250) (ifNeeded o)) := ifNeeded_wrong (inW .none .none 500 500) (by decide +kernel)
/-- 300 is a good code. -/
theorem ifNeeded_wrong4 : ¬IfNeededL (fun o => do let r ← faked (fun c => decide (target c = cs "ehlo")) (rep 250) (ifNeeded o); return r) := ifNeeded_wrong (inW .none .none 300 250) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl
