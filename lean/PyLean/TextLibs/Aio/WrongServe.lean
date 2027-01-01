import PyLean.TextLibs.Aio.BeAddr
import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/base_events.py: wrong functions that the laws of Aio/BeServe.lean and Aio/BeAddr.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### The functions of the module -/
def zsHnW (i : A := yes) : World := mW [] [("_callback", o 2), ("__self__", o 3)] [("isinstance", [i]), ("repr", [.ok (st "<task>")]), ("str", [.ok (st "<handle>")])]
/-- A task is not shown as such. -/
theorem bvHandle_wrong1 : ¬Law BvHandle (fun a => hear "isinstance" no (bvHandle a)) := refutedBy bvHandle_iff me1 zsHnW
theorem bvHandle_wrong2 : ¬Law BvHandle (fun a => hear "isinstance" yes (bvHandle a)) := refutedBy bvHandle_iff me1 (zsHnW no)
theorem bvHandle_wrong3 : ¬Law BvHandle (fun a => andV (st "<handle>") (bvHandle a)) := refutedBy bvHandle_iff me1 zsHnW
theorem bvHandle_wrong4 : ¬Law BvHandle (fun a => passL "AttributeError" (bvHandle a)) := refutedBy bvHandle_iff me1 (mW [] [("_callback", err "AttributeError")] [])
theorem bvPipe_wrong1 : ¬Law BvPipe (fun a => bvPipe (if a = .int (-1) then .int (-2) else a)) := refutedBy bvPipe_iff (.int (-1)) w0
/-- STDOUT is shown as a pipe. -/
theorem bvPipe_wrong2 : ¬Law BvPipe (fun a => bvPipe (if a = .int (-2) then .int (-1) else a)) := refutedBy bvPipe_iff (.int (-2)) w0
theorem bvPipe_wrong3 : ¬Law BvPipe (fun a => return st "<stdout>") := refutedBy bvPipe_iff (.int (-1)) w0
theorem bvPipe_wrong4 : ¬Law BvPipe (fun a => return st "<pipe>") := refutedBy bvPipe_iff (.int 5) w0
def zsPtW (e : A := ok) (h : A := yes) : World := mW [("setsockopt", [e])] [] [("hasattr", [h])]
theorem bvPort_wrong1 : ¬Law BvPort (fun a => hear "hasattr" yes (bvPort a)) := refutedBy bvPort_iff me1 (zsPtW ok no)
/-- The option failed, and nobody is told. -/
theorem bvPort_wrong2 : ¬Law BvPort (fun a => passL "ValueError" (bvPort a)) := refutedBy bvPort_iff me1 (zsPtW ose)
theorem bvPort_wrong3 : ¬Law BvPort (fun a => sk "setsockopt" (bvPort a)) := refutedBy bvPort_iff me1 zsPtW
theorem bvPort_wrong4 : ¬Law BvPort (fun a => argM "setsockopt" (fun l => l.take 2 ++ [.int 0]) (bvPort a)) := refutedBy bvPort_iff me1 zsPtW
/-- SO_REUSEADDR -/
theorem bvPort_wrong5 : ¬Law BvPort (fun a => argM "setsockopt" (fun l => [nthV l 0, .int 2, .int 1]) (bvPort a)) := refutedBy bvPort_iff me1 zsPtW
def zsDnW (c : A := no) (i : A := no) (e : A := ok) : World := mW [("cancelled", [c]), ("exception", [o 3]), ("stop", [e])] [] [("isinstance", [i]), ("futures._get_loop", [o 4])]
/-- run_until_complete() never ends. -/
theorem bvDone_wrong1 : ¬Law BvDone (fun a => sk "stop" (bvDone a)) := refutedBy bvDone_iff me1 zsDnW
/-- The loop is stopped although a SystemExit has ended it: the next run ends at once. -/
theorem bvDone_wrong2 : ¬Law BvDone (fun a => hear "isinstance" no (bvDone a)) := refutedBy bvDone_iff me1 (zsDnW no yes)
theorem bvDone_wrong3 : ¬Law BvDone (fun a => sk "exception" (bvDone a)) := refutedBy bvDone_iff me1 zsDnW
theorem bvDone_wrong4 : ¬Law BvDone (fun a => hear "cancelled" no (bvDone a)) := refutedBy bvDone_iff me1 (zsDnW yes)
theorem bvDone_wrong5 : ¬Law BvDone (fun a => passL "OSError" (bvDone a)) := refutedBy bvDone_iff me1 (zsDnW no no ose)
def zsDyW (f t p : Int) : World := mW [("setsockopt", [ok])] [("family", int f), ("type", int t), ("proto", int p)] []
theorem bvDelay_wrong1 : ¬Law BvDelay (fun a => sk "setsockopt" (bvDelay a)) := refutedBy bvDelay_iff me1 (zsDyW 10 1 6)
/-- Not for IPv6 -/
theorem bvDelay_wrong2 : ¬Law BvDelay (fun a => seeA "family" (int 1) (bvDelay a)) := refutedBy bvDelay_iff me1 (zsDyW 10 1 6)
/-- A Unix socket too -/
theorem bvDelay_wrong3 : ¬Law BvDelay (fun a => seeA "family" (int 2) (bvDelay a)) := refutedBy bvDelay_iff me1 (zsDyW 1 1 6)
theorem bvDelay_wrong4 : ¬Law BvDelay (fun a => seeA "type" (int 1) (bvDelay a)) := refutedBy bvDelay_iff me1 (zsDyW 2 2 6)
theorem bvDelay_wrong5 : ¬Law BvDelay (fun a => seeA "proto" (int 6) (bvDelay a)) := refutedBy bvDelay_iff me1 (zsDyW 2 1 0)
theorem bvDelay_wrong6 : ¬Law BvDelay (fun a => argM "setsockopt" (fun l => l.take 2 ++ [.int 0]) (bvDelay a)) := refutedBy bvDelay_iff me1 (zsDyW 10 1 6)
theorem bvNoDelay_wrong1 : ¬Law BvNoDelay (fun a => bvDelay a) := refutedBy bvNoDelay_iff me1 (zsDyW 2 1 6)
theorem bvNoDelay_wrong2 : ¬Law BvNoDelay (fun a => return a) := refutedBy bvNoDelay_iff me1 (zsDyW 2 1 6)
theorem bvNoDelay_wrong3 : ¬Law BvNoDelay (fun a => fail (rtX [])) := refutedBy bvNoDelay_iff me1 (zsDyW 2 1 6)
theorem bvSsl_wrong1 : ¬Law BvSsl (fun a => return .none) := refutedBy bvSsl_iff (me1, true) (slW [] [("isinstance", [yes])])
theorem bvSsl_wrong2 : ¬Law BvSsl (fun a => passL "TypeError" (bvSsl a)) := refutedBy bvSsl_iff (me1, true) (slW [] [("isinstance", [yes])])
/-- Without the module ssl the name SSLSocket is asked for. -/
theorem bvSsl_wrong3 : ¬Law BvSsl (fun a => bvSsl (a.1, true)) := refutedBy bvSsl_iff (me1, false) (slW [] [("isinstance", [yes])])
theorem bvSsl_wrong4 : ¬Law BvSsl (fun a => bvSsl (a.1, true)) := refutedBy bvSsl_iff (me1, false) (slW [] [("isinstance", [no])])

/-! ### _ipaddr_info() -/
def zsIpW (l : List A := [ok]) : World := slW [] [("hasattr", [yes]), ("socket.inet_pton", l), ("bytes.decode", [.ok (st "::1")]), ("int", [int 7])]
def zsIp1 : IpBy := ⟨st "::1", .int 80, .int 0, .int 1, .int 0, some (.int 5), none, true⟩
/-- IPv6 is never tried. -/
theorem avInfo_wrong1 : ¬Law AvInfo (fun a => avInfo { a with six := false }) := refutedBy avInfo_iff zsIp1 (zsIpW [ose, ok])
theorem avInfo_wrong2 : ¬Law AvInfo (fun a => avInfo { a with flowinfo := none }) := refutedBy avInfo_iff zsIp1 (zsIpW [ose, ok])
theorem avInfo_wrong3 : ¬Law AvInfo (fun a => avInfo { a with scopeid := some (dflt a.scopeid (.int 1)) }) := refutedBy avInfo_iff zsIp1 (zsIpW [ose, ok])
theorem avInfo_wrong4 : ¬Law AvInfo (fun a => avInfo { a with family := .int 2 }) := refutedBy avInfo_iff zsIp1 (zsIpW [ose, ok])
/-- IPv6 is tried first. -/
theorem avInfo_wrong5 : ¬Law AvInfo (fun a => avInfo { a with family := .int 10 }) := refutedBy avInfo_iff zsIp1 (zsIpW [ose, ok])
theorem avInfo_wrong6 : ¬Law AvInfo (fun a => passL "TypeError" (avInfo a)) := refutedBy avInfo_iff zsIp1 (zsIpW [err "TypeError"])
theorem avInfo_wrong7 : ¬Law AvInfo (fun a => avInfo { a with host := st "::2" }) := refutedBy avInfo_iff zsIp1 (zsIpW [ose, ok])
theorem avInfo_wrong8 : ¬Law AvInfo (fun a => avInfo { a with port := .int 0 }) := refutedBy avInfo_iff zsIp1 (zsIpW [ose, ok])
/-- Another protocol, ICMP, is taken for TCP. -/
theorem avInfo_wrong9 : ¬Law AvInfo (fun a => avInfo { a with proto := .int 0 }) := refutedBy avInfo_iff ({ zsIp1 with proto := .int 1 }) (zsIpW [ose, ok])
/-- A raw socket is taken for a stream. -/
theorem avInfo_wrong10 : ¬Law AvInfo (fun a => avInfo { a with type := .int 1 }) := refutedBy avInfo_iff ({ zsIp1 with type := .int 3 }) (zsIpW [ose, ok])
/-- The name of a service becomes the port 0. -/
theorem avInfo_wrong11 : ¬Law AvInfo (fun a => avInfo { a with port := .int 0 }) := refutedBy avInfo_iff ({ zsIp1 with port := st "http" }) (zsIpW [ose, ok])
/-- The zone is cut off. -/
theorem avInfo_wrong12 : ¬Law AvInfo (fun a => avInfo { a with host := st "fe80::1" }) := refutedBy avInfo_iff ({ zsIp1 with host := st "fe80::1%lo" }) (zsIpW [ose, ok])
theorem avInfo_wrong13 : ¬Law AvInfo (fun a => hear "hasattr" yes (avInfo a)) := refutedBy avInfo_iff zsIp1 (slW [] [("hasattr", [no])])

/-! ### _interleave_addrinfos() -/
def zsAdr (f n : Int) : V := V.list [.int f, .int n]
def zsAd5 : V := newV s0 0 (V.list [zsAdr 2 1, zsAdr 2 2, zsAdr 2 3, zsAdr 10 4, zsAdr 10 5])
/-- The addresses stay in their order. -/
theorem avMix_wrong1 : ¬Law AvMix (fun a => (do let l ← listL a.1; lift (newOf l))) := refutedBy avMix_iff (zsAd5, none) w0
/-- Another default -/
theorem avMix_wrong2 : ¬Law AvMix (fun a => avMix (a.1, some (.int 2))) := refutedBy avMix_iff (zsAd5, none) w0
theorem avMix_wrong3 : ¬Law AvMix (fun a => avMix (a.1, none)) := refutedBy avMix_iff (zsAd5, some (.int 3)) w0
/-- One address of the first family too many -/
theorem avMix_wrong4 : ¬Law AvMix (fun a => avMix (a.1, a.2.map fun _ => .int 3)) := refutedBy avMix_iff (zsAd5, some (.int 2)) w0
/-- The list of the caller itself -/
theorem avMix_wrong5 : ¬Law AvMix (fun a => return a.1) := refutedBy avMix_iff (zsAd5, none) w0
theorem avMix_wrong6 : ¬Law AvMix (fun a => passL "IndexError" (avMix a)) := refutedBy avMix_iff (newV s0 0 (V.list []), some (.int 2)) w0
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
