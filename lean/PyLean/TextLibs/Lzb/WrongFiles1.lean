import PyLean.TextLibs.Lzb.WrongFiles

/-! Lib/lzma.py and Lib/bz2.py: wrong functions that the laws of Lzb/Files.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- Another default -/
theorem lzAsk_wrong1 : ¬Law (LzAsk "_check_can_read" "peek" (.int (-1))) (fun a => lzAsk "_check_can_read" "peek" (.int 0) a) := refutedBy lzAsk_iff (me1, none) (lzSW [("peek", [bzA "k"]), ("read", [bzA "k"])])
theorem lzAsk_wrong2 : ¬Law (LzAsk "_check_can_read" "peek" (.int (-1))) (fun a => lzAsk "_check_can_read" "read" (.int (-1)) a) := refutedBy lzAsk_iff (me1, none) (lzSW [("peek", [bzA "k"]), ("read", [bzA "k"])])
theorem lzAsk_wrong3 : ¬Law (LzAsk "_check_can_read" "peek" (.int (-1))) (fun a => lzAsk "_check_not_closed" "peek" (.int (-1)) a) := refutedBy lzAsk_iff (me1, none) (lzSW [("peek", [bzA "k"]), ("read", [bzA "k"])])
/-- Without the check -/
theorem lzAsk_wrong4 : ¬Law (LzAsk "_check_can_read" "peek" (.int (-1))) (fun a => do let b ← rd a.1 "_buffer"; me b "peek" [dflt a.2 (.int (-1))]) := refutedBy lzAsk_iff (me1, none) (lzSW [("peek", [bzA "k"]), ("read", [bzA "k"])])
theorem lzAsk_wrong5 : ¬Law (LzAsk "_check_can_read" "peek" (.int (-1))) (fun a => andV (bz "") (lzAsk "_check_can_read" "peek" (.int (-1)) a)) := refutedBy lzAsk_iff (me1, none) (lzSW [("peek", [bzA "k"]), ("read", [bzA "k"])])
theorem lzAsk1_wrong1 : ¬Law (LzAsk1 "_check_can_read" "readinto") (fun a => lzAsk1 "_check_can_read" "readinto1" a) := refutedBy lzAsk1_iff (me1, .obj 30) (lzSW [("readinto", [int 2]), ("readinto1", [int 2])])
theorem lzAsk1_wrong2 : ¬Law (LzAsk1 "_check_can_read" "readinto") (fun a => do let b ← rd a.1 "_buffer"; me b "readinto" [a.2]) := refutedBy lzAsk1_iff (me1, .obj 30) (lzSW [("readinto", [int 2]), ("readinto1", [int 2])])
theorem lzAsk1_wrong3 : ¬Law (LzAsk1 "_check_can_read" "readinto") (fun a => lzAsk1 "_check_can_read" "readinto" (a.1, .none)) := refutedBy lzAsk1_iff (me1, .obj 30) (lzSW [("readinto", [int 2]), ("readinto1", [int 2])])
theorem lzAsk1_wrong4 : ¬Law (LzAsk1 "_check_can_read" "readinto") (fun a => andV .none (lzAsk1 "_check_can_read" "readinto" a)) := refutedBy lzAsk1_iff (me1, .obj 30) (lzSW [("readinto", [int 2]), ("readinto1", [int 2])])
/-- A negative size is not given. -/
theorem lzRead1_wrong1 : ¬Law LzRead1 (fun a => lzAsk "_check_can_read" "read1" (.int (-1)) a) := refutedBy lzRead1_iff (me1, none) (lzSW [("read1", [bzA "k"])])
theorem lzRead1_wrong2 : ¬Law LzRead1 (fun a => lzRead1 (a.1, some (.int 5))) := refutedBy lzRead1_iff (me1, none) (lzSW [("read1", [bzA "k"])])
theorem lzRead1_wrong3 : ¬Law LzRead1 (fun a => argM "read1" (fun _ => [.int 8192]) (lzRead1 a)) := refutedBy lzRead1_iff (me1, none) (lzSW [("read1", [bzA "k"])])
theorem lzRead1_wrong4 : ¬Law LzRead1 (fun a => sk "_check_can_read" (lzRead1 a)) := refutedBy lzRead1_iff (me1, none) (lzSW [("read1", [bzA "k"])])
theorem lzGoto_wrong1 : ¬Law (LzGoto "_check_can_seek") (fun a => lzGoto "_check_can_read" a) := refutedBy lzGoto_iff (me1, .int 7, none) lzSW
theorem lzGoto_wrong2 : ¬Law (LzGoto "_check_can_seek") (fun a => lzGoto "_check_can_seek" (a.1, a.2.1, some (.int 1))) := refutedBy lzGoto_iff (me1, .int 7, none) lzSW
theorem lzGoto_wrong3 : ¬Law (LzGoto "_check_can_seek") (fun a => argM "seek" (·.take 1) (lzGoto "_check_can_seek" a)) := refutedBy lzGoto_iff (me1, .int 7, none) lzSW
theorem lzGoto_wrong4 : ¬Law (LzGoto "_check_can_seek") (fun a => return a.2.1) := refutedBy lzGoto_iff (me1, .int 7, none) lzSW
theorem lzHas_wrong1 : ¬Law (LzHas 1) (fun a => lzHas 2 a) := refutedBy lzHas_iff me1 lzSW
theorem lzHas_wrong2 : ¬Law (LzHas 1) (fun a => return .bool true) := refutedBy lzHas_iff me1 lzSW
theorem lzHas_wrong3 : ¬Law (LzHas 1) (fun a => sk "_check_not_closed" (lzHas 1 a)) := refutedBy lzHas_iff me1 lzSW
theorem lzHas_wrong4 : ¬Law (LzHas 1) (fun a => andV .none (lzHas 1 a)) := refutedBy lzHas_iff me1 lzSW
theorem lzSeeks_wrong1 : ¬Law LzSeeks (fun a => me a "readable") := refutedBy lzSeeks_iff me1 lzSW
theorem lzSeeks_wrong2 : ¬Law LzSeeks (fun a => do let q ← rd a "_buffer"; me q "seekable") := refutedBy lzSeeks_iff me1 lzSW
theorem lzSeeks_wrong3 : ¬Law LzSeeks (fun a => return .bool true) := refutedBy lzSeeks_iff me1 lzSW
theorem lzSeeks_wrong4 : ¬Law LzSeeks (fun a => andV .none (lzSeeks a)) := refutedBy lzSeeks_iff me1 (lzSW [("readable", [no])])
theorem lzNo_wrong1 : ¬Law LzNo (fun a => me a "fileno") := refutedBy lzNo_iff me1 lzSW
theorem lzNo_wrong2 : ¬Law LzNo (fun a => sk "_check_not_closed" (lzNo a)) := refutedBy lzNo_iff me1 lzSW
theorem lzNo_wrong3 : ¬Law LzNo (fun a => return .int 5) := refutedBy lzNo_iff me1 lzSW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
