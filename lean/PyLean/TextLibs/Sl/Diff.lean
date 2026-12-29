import PyLean.TextLibs.Sl.Sub
import PyLean.TextLibs.Ut.Diff

/-! Handler for the cases of difftest/textlibs_smtplib.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)

def sixth (l : List (Option V)) (i : Nat) : Option V := (l[i]?).join
def rop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  let x := fun i => sixth l i
  let init : InitArgs := ⟨x 0, x 1, x 2, x 3, x 4⟩
  match s, args with
  | "responseX", [o, c, m] => return responseX o c m
  | "senderX", [o, c, m, a] => return senderX o c m a
  | "recipientsX", [o, r] => return recipientsX o r
  | "quoteaddr", [a] => return quoteaddr (← kindsOf j) a
  | "addrOnly", [a] => return addrOnly a
  | "quotedata", [a] => return quotedata (← kindsOf j) a
  | "quotePeriods", [a] => return quotePeriods (← kindsOf j) a
  | "fixEols", [a] => return fixEolsV (← kindsOf j) a
  | "init", [o] => return smtpInitA (o, init)
  | "enter", [o] => return smtpEnter o
  | "exit", [o, a] => return smtpExitA (o, a.members.getD [])
  | "setDebug", [o, a] => return setDebug o a
  | "printDebug", [o, a] => return printDebug o (a.members.getD [])
  | "getSocket", [o, h, p, t] => return getSocket o h p t
  | "connect", [o] => return connectA (o, (x 0).bind textO, x 1, x 2)
  | "send", [o, a] => return sendM (← kindsOf j) o a
  | "putcmd", [o, .str c] => return putcmdA (o, c, x 0)
  | "getreply", [o] => return total fun w s => loopM (replyStep o) 1000 none w s
  | "docmd", [o, c] => return docmdA (o, c, x 0)
  | "helo", [o] => return heloA (o, x 0)
  | "ehlo", [o] => return ehloA (o, x 0)
  | "hasExtn", [o, a] => return hasExtn o a
  | "help", [o] => return helpA (o, x 0)
  | "rset", [o] => return rsetM o
  | "rsetSafe", [o] => return rsetSafe o
  | "noop", [o] => return noop o
  | "mail", [o, a] => return mailA (← kindsOf j, o, a, x 0)
  | "rcpt", [o, a] => return rcptA (← kindsOf j, o, a, x 0)
  | "data", [o, a] => return dataM (← kindsOf j, o, a)
  | "verify", [o, a] => return verifyM "vrfy" o a
  | "expn", [o, a] => return verifyM "expn" o a
  | "ifNeeded", [o] => return ifNeeded o
  | "auth", [o, m, f] => return total (authRun 1000 (o, m, f, x 0))
  | "cram", [o] => return cramM (o, x 0)
  | "plain", [o] => return plainM (o, x 0)
  | "loginName", [o] => return loginM (o, x 0)
  | "login", [o, u, p] => return loginA (o, u, p, x 0)
  | "tls", [o] => return tlsA (o, x 0)
  | "sendmail", [o, a, b, m] => return sendmail { k := ← kindsOf j, o := o, sender := a, to := b, msg := m, mo := x 0, ro := x 1 }
  | "sendMessage", [o, m] => return sendMessage { k := ← kindsOf j, o := o, sender := x 0, to := x 1, msg := m, mo := x 2, ro := x 3 }
  | "close", [o] => return smtpClose o
  | "quit", [o] => return quitM o
  | "sslInit", [o] => return sslInit (o, init, x 5)
  | "sslSocket", [o, h, p, t] => return sslSocket (o, h, p, t)
  | "lmtpInit", [o] => return lmtpInit (o, init)
  | "lmtpConnect", [o] => return lmtpConnect (o, (x 0).bind textO, x 1, x 2)
  | "prompt", [a] => return promptM a
  | s, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← rop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl
