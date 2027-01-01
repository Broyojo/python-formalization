import PyLean.TextLibs.Aio.SslLife
import PyLean.TextLibs.Aio.UnixDiff

/-! Handler for the cases of difftest/textlibs_aiossl.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/asyncio/sslproto.py; `x i` is the i-th argument that may be left out. The class of each object of the test is called AnObject. -/
def kopSsl (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  match s, args with
  | "aslmContext", [a, b] => go (ztContext (a, b))
  | "aslmFlow", [.int k] => go (ztFlow ⟨(x 0).getD .none, (x 1).getD .none, k⟩)
  | "asltInit", [o, l, p] => go (ztInit (o, l, p))
  | "asltExtra", [o, n] => go (ztExtra (o, n, x 0))
  | "asltSetProto", [o, p] => go (ztSetProto (o, p))
  | "asltGetProto", [o] => go (ztField "_app_protocol" o)
  | "asltPaused", [o] => go (ztField "_app_writing_paused" o)
  | "asltClosing", [o] => go (ztClosing o)
  | "asltClose", [o] => go (ztClose o)
  | "asltDel", [o] => go (ztDel (o, x 0))
  | "asltReading", [o] => go (ztReading o)
  | "asltPause", [o] => go (ztPause o)
  | "asltResume", [o] => go (ztResume o)
  | "asltSetW", [o] => go (ztLimits "_set_write_buffer_limits" "_control_app_writing" (o, x 0, x 1))
  | "asltSetR", [o] => go (ztLimits "_set_read_buffer_limits" "_control_ssl_reading" (o, x 0, x 1))
  | "asltLimitsW", [o] => go (ztPair "_outgoing_low_water" "_outgoing_high_water" o)
  | "asltLimitsR", [o] => go (ztPair "_incoming_low_water" "_incoming_high_water" o)
  | "asltSizeW", [o] => go (ztSize "_get_write_buffer_size" o)
  | "asltSizeR", [o] => go (ztSize "_get_read_buffer_size" o)
  | "asltWrite", [o, d] => go (ztWrite ⟨o, d, cs "AnObject"⟩)
  | "asltLines", [o, l] => go (ztLines (o, l))
  | "asltWriteEof", [o] => go (ztEof o)
  | "asltCanEof", [o] => go (ztCanEof o)
  | "asltAbort", [o] => go (ztAbort o)
  | "asltForce", [o, e] => go (ztForce (o, e))
  | "asltBacklog", [o, d] => go (ztBacklog (o, d))
  | "aslpInit", [o, l, p, c, aw] => go (zpInit ⟨true, o, l, p, c, aw, x 0, x 1, x 2, x 3, x 4⟩)
  | "aslpInitNo", [o, l, p, c, aw] => go (zpInit ⟨false, o, l, p, c, aw, x 0, x 1, x 2, x 3, x 4⟩)
  | "aslpSetApp", [o, p] => go (zpSetApp (o, p))
  | "aslpWake", [o] => go (zpWake (o, x 0))
  | "aslpGetApp", [o] => go (zpApp o)
  | "aslpClosing", [o] => go (zpClosing o)
  | "aslpGetBuffer", [o, n] => go (zpGetBuffer (o, n))
  | "aslpExtra", [o, n] => go (zpExtra (o, n, x 0))
  | "aslpSet", [o, v] => go (zsSet (o, v))
  | "aslpSizeW", [o] => go (zpOutSize o)
  | "aslpSizeR", [o] => go (zpInSize o)
  | "aslpLimitsW", [o] => go (zpLimits "_outgoing_high_water" "_outgoing_low_water" 512 (o, x 0, x 1))
  | "aslpLimitsR", [o] => go (zpLimits "_incoming_high_water" "_incoming_low_water" 256 (o, x 0, x 1))
  | "aslpPauseApp", [o] => go (zpPauseApp o)
  | "aslpResumeApp", [o] => go (zpResumeApp o)
  | "aslpResumed", [o] => go (zpResumed o)
  | "aslpAppFlow", [o] => go (zpAppFlow o)
  | "aslpWireFlow", [o] => go (zpWireFlow o)
  | "aslpPauseWire", [o] => go (zpPauseWire o)
  | "aslpResumeWire", [o] => go (zpResumeWire o)
  | "aslpMade", [o, t] => go (zcMade (o, t))
  | "aslpLost", [o, e] => go (zcLost (o, e))
  | "aslpUpdated", [o, n] => go (zcUpdated (o, n))
  | "aslpEof", [o] => go (zcGotEof o)
  | "aslpStart", [o] => go (zhStart o)
  | "aslpLateHand", [o] => go (zhLate o)
  | "aslpHand", [o] => go (zhDo o)
  | "aslpComplete", [o, e] => if e = .none then go (zhComplete o .fine) else if e = cls "ConnectionResetError" then go (zhComplete o .reset) else match asX e with | some e => go (zhComplete o (.hurt e)) | none => throw s
  | "aslpStop", [o] => go (zdStart o)
  | "aslpLateStop", [o] => go (zdLate o)
  | "aslpFlush", [o] => go (zdFlush o)
  | "aslpShut", [o] => go (zdDo o)
  | "aslpShutDone", [o, e] => go (zdDone (o, e))
  | "aslpAbort", [o, e] => go (zdAbort (o, e))
  | "aslpApp", [o, l] => go (zwApp (o, l))
  | "aslpWrite", [o] => go (zwDo o)
  | "aslpOut", [o] => go (zwOut o)
  | "aslpRead", [o] => go (zrDo o)
  | "aslpBuffered", [o] => go (zrBuffered o)
  | "aslpCopied", [o] => go (zrCopied o)
  | "aslpCallEof", [o] => go (zrEof o)
  | "aslpFatal", [o, e] => match asX e with | some e => go (zeFatal (o, e, x 0)) | none => throw s
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
