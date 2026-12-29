import PyLean.TextLibs.Xs.Diff
import PyLean.TextLibs.Im.Dates
import PyLean.TextLibs.Im.Reads
import PyLean.TextLibs.Im.Calls
import PyLean.TextLibs.Im.Idle
import PyLean.TextLibs.Im.Stream
import PyLean.TextLibs.Im.Log

/-! `im.` difftest cases, see difftest/textlibs_imaplib.py; as Xs/Diff.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
set_option maxHeartbeats 1000000 in
def rop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  match s, args, l with
  | "parenDepth", [d], [n] => return parenDepth d (dflt n (.int 0))
  | "atom", [a], _ | "sequenceSet", [a], _ => return same a
  | "setQuote", [a], _ => return setQuote a
  | "fetchParts", [a], _ => return fetchParts a
  | "quote", [a], _ => return quote a
  | "astring", [a], _ => return astring a
  | "listMailbox", [a], _ => return listMailbox a
  | "authInit", [m], _ => return authInit m
  | "authProcess", [d], _ => return authProcess d
  | "authEncode", [i], _ => return authEncode 60 i
  | "authDecode", [i], _ => return authDecode i
  | "internaldate", [r], _ => return internaldate r
  | "int2AP", [n], _ => return int2AP n
  | "parseFlags", [r], _ => return parseFlags r
  | "time2", [d], _ => return time2Internaldate 60 d
  | "getattr", [n], _ => return moduleGetattr n
  | "match", [c, x], _ => return matchS c x
  | "newTag", _, _ => return newTag
  | "getLine", _, _ => return getLine
  | "append", [t, d], _ => return appendUntagged t d
  | "checkBye", _, _ => return checkBye
  | "command", n :: a, _ => return command 60 n a
  | "complete", [n, t], _ => return commandComplete n t
  | "simple", n :: a, _ => return simpleCommand n a
  | "getCaps", _, _ => return getCapabilities
  | "refresh", _, [c] => return refreshCapabilities (dflt c (.bool false))
  | "response", _, [t] => return getResponse 60 (dflt t (.bool false))
  | "reads", [pre, stream, tc], _ =>
    let pre := (rawOf pre).getD []
    let s0 : S := { attrs := fun n => [(cs "self.debug", V.int 0), (cs "self._encoding", st "ascii"), (cs "self.tagre", tagreV pre), (cs "self.Literal", literalV), (cs "self.Untagged_status", statusV), (cs "self.tagged_commands", tc), (cs "the stream", stream), (cs "the answers", V.list []), (cs "self.continuation_response", .none)].lookup n }
    let (r, s) := getResponse 60 (.bool false) (wire pre) s0
    let at_ (n : String) : V := (s.attrs (cs n)).getD .none
    return do let v ← (fun _ s => (r, s) : M V); return Dt.tupleV [v, at_ "self.tagged_commands", at_ "self.continuation_response", at_ "the answers", at_ "the stream", V.list [untaggedresponseP, continuationP, responsecodeP, literalV, statusV, tagreV pre]]
  | "tagged", [t], [e] => return getTagged t (dflt e (.bool false)) 60
  | "untagged", [t, d, n], _ => return untaggedResponse t d n
  | "check", [], _ => return check
  | "noop", [], _ => return noop
  | "capability", [], _ => return capability
  | "expunge", [], _ => return expunge
  | "namespace", [], _ => return namespace_
  | "recent", [], _ => return recent
  | "logout", [], _ => return logout
  | "close", [], _ => return (leaving "CLOSE")
  | "unselect", [], _ => return (leaving "UNSELECT")
  | "create", [a], _ => return create a
  | "delete", [a], _ => return delete a
  | "proxyauth", [a], _ => return proxyauth a
  | "subscribe", [a], _ => return subscribe a
  | "unsubscribe", [a], _ => return unsubscribe a
  | "getacl", [a], _ => return getacl a
  | "getquota", [a], _ => return getquota a
  | "myrights", [a], _ => return myrights a
  | "getquotaroot", [a], _ => return getquotaroot a
  | "enable", [a], _ => return enable a
  | "cram", [a], _ => return cramAuth a
  | "copy", [a, b], _ => return copy a b
  | "deleteacl", [a, b], _ => return deleteacl a b
  | "rename", [a, b], _ => return rename a b
  | "fetch", [a, b], _ => return fetch a b
  | "setquota", [a, b], _ => return setquota a b
  | "status", [a, b], _ => return status a b
  | "login", [a, b], _ => return login a b
  | "authenticate", [a, b], _ => return authenticate a b
  | "loginCram", [a, b], _ => return loginCram a b
  | "setacl", [a, b, c], _ => return setacl a b c
  | "getannotation", [a, b, c], _ => return getannotation a b c
  | "store", [a, b, c], _ => return store_ a b c
  | "partial", [a, b, c, d], _ => return partial_ a b c d
  | "appendC", [a, b, c, d], _ => return append a b c d
  | "responseC", [a], _ => return response a
  | "setannotation", a :: l, _ => return setannotation a l
  | "search", a :: l, _ => return search a l
  | "sort", a :: b :: l, _ => return sort a b l
  | "thread", a :: b :: l, _ => return thread a b l
  | "uid", a :: l, _ => return uid a l
  | "xatom", a :: l, _ => return xatom a l
  | "list", _, [a, b] => return boxesA "LIST" a b
  | "lsub", _, [a, b] => return boxesA "LSUB" a b
  | "idle", _, [a] => return idle a
  | "select", _, [a, b] => return select (dflt a (st "INBOX")) (dflt b (.bool false))
  | "starttls", _, [a] => return starttls (dflt a .none)
  | "sslInit", _, [h, p, c, t] => return sslInit (dflt h (st "")) (dflt p (.int 993)) (dflt c .none) (dflt t .none)
  | "sslSocket", [t], _ => return sslSocket t
  | "sslOpen", _, [h, p, t] => return sslOpen (dflt h (st "")) (dflt p (.int 993)) (dflt t .none)
  | "streamInit", [c], _ => return streamInit c
  | "streamOpen", _, [h, p, t] => return streamOpen (dflt h .none) (dflt p .none) (dflt t .none)
  | "streamRead", [n], _ => return streamRead n
  | "streamReadline", _, _ => return streamReadline
  | "streamSend", [d], _ => return streamSend d
  | "streamShutdown", _, _ => return streamShutdown
  | "init", _, [h, p, t] => return imapInit (dflt h (st "")) (dflt p (.int 143)) (dflt t .none)
  | "modeAscii", _, _ => return modeAscii
  | "modeUtf8", _, _ => return modeUtf8
  | "connect", _, _ => return imapConnect
  | "imapGetattr", [a], _ => return imapGetattr a
  | "imapEnter", _, _ => return imapEnter
  | "imapExit", a, _ => return imapExit a
  | "createSocket", [t], _ => return createSocket t
  | "open", _, [h, p, t] => return imapOpen (dflt h (st "")) (dflt p (.int 143)) (dflt t .none)
  | "fileGet", _, _ => return fileGet
  | "fileSet", [v], _ => return fileSet v
  | "closeFile", _, _ => return closeFile
  | "read", [n], _ => return imapRead 60 n
  | "readline", _, _ => return imapReadline 60
  | "send", [d], _ => return imapSend d
  | "shutdown", _, _ => return imapShutdown
  | "socket", _, _ => return imapSocket
  | "mesg", [m], [t] => return imapMesg m (dflt t .none)
  | "dump", [d], _ => return imapDump 60 d
  | "log", [l], _ => return imapLog l
  | "printLog", _, _ => return printLog 60 60
  | "run", [c, a], _ => return imapRun 60 c a
  | "idlerInit", _, [d] => return idlerInit (dflt d .none)
  | "idlerIter", _, _ => return idlerIter
  | "idlerEnter", _, _ => return idlerEnter 60
  | "idlerExit", [t, _, _], _ => return idlerExit 60 t
  | "idlerPop", [t], [d] => return idlerPop t (dflt d noResp)
  | "idlerNext", _, _ => return idlerNext
  | "burst", p :: e, [i] => do
    let place : At ← match p with | .str t => if t = cs "start" then pure .start else if t = cs "first" then pure .first else pure .more | _ => throw s
    let thrown : Option X ← match e with | [] => pure none | [e] => (match (V.members e).bind (·.mapM fun v => match v with | .str t => some t | _ => none) with | some (t :: mro) => pure (some ⟨mro, t⟩) | _ => throw s) | _ => throw s
    return do match ← burst (dflt i (cls "0.1")) place thrown with
      | none => return .none
      | some (v, p) => return Dt.tupleV [v, st (match p with | .start => "start" | .first => "first" | .more => "more")]
  | _, _, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← rop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jxs e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
