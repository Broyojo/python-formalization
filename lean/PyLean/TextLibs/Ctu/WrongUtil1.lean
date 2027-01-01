import PyLean.TextLibs.Ctu.WrongUtil

/-! Lib/ctypes/util.py: wrong functions that the laws of Ctu/Util.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem ctuElf_wrong1 : ¬Law CtuElf (fun a => argM "read" (fun _ => []) (ctuElf a)) := refutedBy ctuElf_iff (st "/x") cuW
/-- As text -/
theorem ctuElf_wrong2 : ¬Law CtuElf (fun a => argF "io.open" (·.take 1) (ctuElf a)) := refutedBy ctuElf_iff (st "/x") cuW
theorem ctuElf_wrong3 : ¬Law CtuElf (fun a => do let _ ← ctuElf a; return .bool false) := refutedBy ctuElf_iff (st "/x") cuW
theorem ctuElf_wrong4 : ¬Law CtuElf (fun a => passL "PermissionError" (ctuElf a)) := refutedBy ctuElf_iff (st "/x") (cuW [("io.open", [oops "PermissionError" ["OSError"]])])
theorem ctuElf_wrong5 : ¬Law CtuElf (fun a => sk "with end" (ctuElf a)) := refutedBy ctuElf_iff (st "/x") cuW
theorem ctuGcc_wrong1 : ¬Law CtuGcc (fun a => argF "os.fsencode" (fun _ => [st "lib%s"]) (ctuGcc a)) := refutedBy ctuGcc_iff (st "m") cuW
theorem ctuGcc_wrong2 : ¬Law CtuGcc (fun a => sk "re.escape" (ctuGcc a)) := refutedBy ctuGcc_iff (st "m") cuW
theorem ctuGcc_wrong3 : ¬Law CtuGcc (fun a => argF "subprocess.Popen" (fun _ => [V.list [st "/bin/gcc"]]) (ctuGcc a)) := refutedBy ctuGcc_iff (st "m") cuW
theorem ctuGcc_wrong4 : ¬Law CtuGcc (fun a => nk "subprocess.Popen" (ctuGcc a)) := refutedBy ctuGcc_iff (st "m") cuW
theorem ctuGcc_wrong5 : ¬Law CtuGcc (fun a => sk "close" (ctuGcc a)) := refutedBy ctuGcc_iff (st "m") cuW
/-- The first one, whatever it is -/
theorem ctuGcc_wrong6 : ¬Law CtuGcc (fun a => hear "_is_elf" yes (ctuGcc a)) := refutedBy ctuGcc_iff (st "m") cuW
theorem ctuGcc_wrong7 : ¬Law CtuGcc (fun a => hear "shutil.which" nn (ctuGcc a)) := refutedBy ctuGcc_iff (st "m") cuW
/-- The file stays when gcc cannot be started. -/
theorem ctuGcc_wrong8 : ¬Law CtuGcc (fun a => sk "close" (ctuGcc a)) := refutedBy ctuGcc_iff (st "m") cuN
theorem ctuGcc_wrong9 : ¬Law CtuGcc (fun a => argF "shutil.which" (fun _ => [st "cc"]) (ctuGcc a)) := refutedBy ctuGcc_iff (st "m") cuW
theorem ctuGcc_wrong10 : ¬Law CtuGcc (fun a => andV .none (ctuGcc a)) := refutedBy ctuGcc_iff (st "m") cuW
theorem ctuSoname_wrong1 : ¬Law CtuSoname (fun a => argF "subprocess.Popen" (fun _ => [V.list [.obj 1, st "-p", a]]) (ctuSoname a)) := refutedBy ctuSoname_iff (st "/lib/libm.so") cuW
theorem ctuSoname_wrong2 : ¬Law CtuSoname (fun a => argF "re.search" (fun l => l.drop 1) (ctuSoname a)) := refutedBy ctuSoname_iff (st "/lib/libm.so") cuW
theorem ctuSoname_wrong3 : ¬Law CtuSoname (fun a => argM "group" (fun _ => [.int 0]) (ctuSoname a)) := refutedBy ctuSoname_iff (st "/lib/libm.so") cuW
theorem ctuSoname_wrong4 : ¬Law CtuSoname (fun a => nk "subprocess.Popen" (ctuSoname a)) := refutedBy ctuSoname_iff (st "/lib/libm.so") cuW
theorem ctuSoname_wrong5 : ¬Law CtuSoname (fun a => ctuSoname (st "")) := refutedBy ctuSoname_iff (st "/lib/libm.so") cuW
theorem ctuSoname_wrong6 : ¬Law CtuSoname (fun a => ctuSoname (st "x")) := refutedBy ctuSoname_iff .none cuW
theorem ctuSoname_wrong7 : ¬Law CtuSoname (fun a => do let _ ← ctuSoname a; fail (builtinX "OSError" [] (cs "objdump"))) := refutedBy ctuSoname_iff (st "/lib/libm.so") cuN
theorem ctuConf_wrong1 : ¬Law CtuConf (fun a => hear "struct.calcsize" (.ok (.int 4)) (ctuConf a)) := refutedBy ctuConf_iff (st "m") cuW
theorem ctuConf_wrong2 : ¬Law CtuConf (fun a => argF "os.fsencode" (fun _ => [st "\\s+(libm\\.[^\\s]+)\\s+\\(libc6"]) (ctuConf a)) := refutedBy ctuConf_iff (st "m") cuW
theorem ctuConf_wrong3 : ¬Law CtuConf (fun a => nk "subprocess.Popen" (ctuConf a)) := refutedBy ctuConf_iff (st "m") cuW
theorem ctuConf_wrong4 : ¬Law CtuConf (fun a => argM "group" (fun _ => [.int 0]) (ctuConf a)) := refutedBy ctuConf_iff (st "m") cuW
theorem ctuConf_wrong5 : ¬Law CtuConf (fun a => hear "re.search" nn (ctuConf a)) := refutedBy ctuConf_iff (st "m") cuW
theorem ctuConf_wrong6 : ¬Law CtuConf (fun a => passL "ValueError" (ctuConf a)) := refutedBy ctuConf_iff (st "m") (cuW [("subprocess.Popen", [oops "ValueError"])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
