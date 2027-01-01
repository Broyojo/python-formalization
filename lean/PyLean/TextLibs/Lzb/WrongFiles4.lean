import PyLean.TextLibs.Lzb.WrongFiles

/-! Lib/lzma.py and Lib/bz2.py: wrong functions that the laws of Lzb/Files.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem lzbMake_wrong10 : ¬Law LzbMake (fun a => argF "builtins.open" (fun _ => [st "/x", st "w"]) (lzbMake a)) := refutedBy lzbMake_iff lbP lzM
theorem lzbMake_wrong11 : ¬Law LzbMake (fun a => setTo "_pos" (.int 1) (lzbMake a)) := refutedBy lzbMake_iff lbP (lzM [] [("_mode", int 3)])
theorem lzbLines_wrong1 : ¬Law (LzbLines "readline") (fun a => lzbLines "readlines" a) := refutedBy lzbLines_iff (me1, none) (lzSW [("readline", [bzA "k"]), ("readlines", [o 41])])
theorem lzbLines_wrong2 : ¬Law (LzbLines "readline") (fun a => lzbLines "readline" (a.1, some (.int 0))) := refutedBy lzbLines_iff (me1, none) (lzSW [("readline", [bzA "k"]), ("readlines", [o 41])])
theorem lzbLines_wrong3 : ¬Law (LzbLines "readline") (fun a => sk "_check_can_read" (lzbLines "readline" a)) := refutedBy lzbLines_iff (me1, none) (lzSW [("readline", [bzA "k"]), ("readlines", [o 41])])
theorem lzbLines_wrong4 : ¬Law (LzbLines "readline") (fun a => passL "TypeError" (lzbLines "readline" a)) := refutedBy lzbLines_iff (me1, some .none) (lzSW [("readline", [bzA "k"]), ("readlines", [o 41])])
/-- __index__() is asked. -/
theorem lzbLines_wrong5 : ¬Law (LzbLines "readline") (fun a => argM "readline" (fun _ => [.obj 30]) (lzbLines "readline" a)) := refutedBy lzbLines_iff (me1, some (.obj 30)) (lzSW [("readline", [bzA "k"]), ("readlines", [o 41])])
theorem lzbPutAll_wrong1 : ¬Law LzbPutAll (fun a => return .none) := refutedBy lzbPutAll_iff (me1, .obj 30) lzM
theorem lzbPutAll_wrong2 : ¬Law LzbPutAll (fun a => argF "_streams.BaseStream.writelines" (·.reverse) (lzbPutAll a)) := refutedBy lzbPutAll_iff (me1, .obj 30) lzM
theorem lzbPutAll_wrong3 : ¬Law LzbPutAll (fun a => sk "_streams.BaseStream.writelines" (lzbPutAll a)) := refutedBy lzbPutAll_iff (me1, .obj 30) lzM
theorem lzmOpen_wrong1 : ¬Law LzmOpen (fun a => lzmOpen { a with mode := some (st "r") }) := refutedBy lzmOpen_iff loA lzM
theorem lzmOpen_wrong2 : ¬Law LzmOpen (fun a => lzmOpen { a with check := some (.int 0) }) := refutedBy lzmOpen_iff loA lzM
theorem lzmOpen_wrong3 : ¬Law LzmOpen (fun a => lzmOpen { a with preset := some (.int 6) }) := refutedBy lzmOpen_iff loA lzM
theorem lzmOpen_wrong4 : ¬Law LzmOpen (fun a => lzmOpen { a with format := some (.int 0) }) := refutedBy lzmOpen_iff loA lzM
theorem lzmOpen_wrong5 : ¬Law LzmOpen (fun a => passL "ValueError" (lzmOpen a)) := refutedBy lzmOpen_iff ({ loA with encoding := some (st "utf-8") }) lzM
theorem lzmOpen_wrong6 : ¬Law LzmOpen (fun a => passL "ValueError" (lzmOpen a)) := refutedBy lzmOpen_iff ({ loA with mode := some (st "rtb") }) lzM
theorem lzmOpen_wrong7 : ¬Law LzmOpen (fun a => argF "LZMAFile" (fun _ => [st "/x", st "rt"]) (lzmOpen a)) := refutedBy lzmOpen_iff loT lzM
theorem lzmOpen_wrong8 : ¬Law LzmOpen (fun a => argF "io.TextIOWrapper" (·.take 1) (lzmOpen a)) := refutedBy lzmOpen_iff loT lzM
theorem lzmOpen_wrong9 : ¬Law LzmOpen (fun a => sk "io.text_encoding" (lzmOpen a)) := refutedBy lzmOpen_iff loT lzM
theorem lzbOpen_wrong1 : ¬Law LzbOpen (fun a => lzbOpen { a with mode := some (st "r") }) := refutedBy lzbOpen_iff boA lzM
theorem lzbOpen_wrong2 : ¬Law LzbOpen (fun a => lzbOpen { a with level := some (.int 5) }) := refutedBy lzbOpen_iff boA lzM
theorem lzbOpen_wrong3 : ¬Law LzbOpen (fun a => passL "ValueError" (lzbOpen a)) := refutedBy lzbOpen_iff ({ boA with errors := some (st "strict") }) lzM
theorem lzbOpen_wrong4 : ¬Law LzbOpen (fun a => passL "ValueError" (lzbOpen a)) := refutedBy lzbOpen_iff ({ boA with mode := some (st "rtb") }) lzM
theorem lzbOpen_wrong5 : ¬Law LzbOpen (fun a => argF "BZ2File" (fun _ => [st "/x", st "rt"]) (lzbOpen a)) := refutedBy lzbOpen_iff boT lzM
theorem lzbOpen_wrong6 : ¬Law LzbOpen (fun a => argF "io.TextIOWrapper" (·.take 1) (lzbOpen a)) := refutedBy lzbOpen_iff boT lzM
theorem lzmPack_wrong1 : ¬Law LzmPack (fun a => lzmPack { a with format := some (.int 2) }) := refutedBy lzmPack_iff ⟨bz "abc", none, none, none, none⟩ lzM
theorem lzmPack_wrong2 : ¬Law LzmPack (fun a => lzmPack { a with check := some (.int 0) }) := refutedBy lzmPack_iff ⟨bz "abc", none, none, none, none⟩ lzM
theorem lzmPack_wrong3 : ¬Law LzmPack (fun a => lzmPack { a with preset := some (.int 6) }) := refutedBy lzmPack_iff ⟨bz "abc", none, none, none, none⟩ lzM
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
