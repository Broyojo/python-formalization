import PyLean.TextLibs.Ctp.WrongCtp

/-! Lib/ctypes/__init__.py: wrong functions that the laws of Ctp/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem ctpGet_wrong3 : ¬Law (CtpGet) (fun a => sk "warnings._deprecated" (ctpGet a)) := refutedBy ctpGet_iff (.obj 5, .obj 6, none) ctpNo
/-- None is not written as an argument. -/
theorem ctpGet_wrong4 : ¬Law (CtpGet) (fun a => argM "get" (fun l => [l.getD 0 .none]) (ctpGet a)) := refutedBy ctpGet_iff (.obj 5, .obj 6, none) ctpNo
/-- Nothing is asked. -/
theorem ctpHas_wrong1 : ¬Law (CtpHas) (fun a => return .bool true) := refutedBy ctpHas_iff (.obj 5, .obj 6) ctpW
theorem ctpHas_wrong2 : ¬Law (CtpHas) (fun a => (do let _ ← ctpHas a; return .bool true)) := refutedBy ctpHas_iff (.obj 5, .obj 6) ctpNo
/-- This one warns too. -/
theorem ctpHas_wrong3 : ¬Law (CtpHas) (fun a => (do let _ ← fn "warnings._deprecated" [ctpOld] [(cs "remove", V.list [.int 3, .int 19])]; ctpHas a)) := refutedBy ctpHas_iff (.obj 5, .obj 6) ctpW
/-- The type is given, not whether there is one. -/
theorem ctpHas_wrong4 : ¬Law (CtpHas) (fun a => ctpTake a) := refutedBy ctpHas_iff (.obj 5, .obj 6) ctpW
/-- from_param is not set. -/
theorem ctpReset_wrong1 : ¬Law (CtpReset) (fun a => (do let _ ← me ctpFall "clear"; let _ ← me ctpFuncs "clear"; return V.none)) := refutedBy ctpReset_iff () ctpW
/-- The other order -/
theorem ctpReset_wrong2 : ¬Law (CtpReset) (fun a => (do let _ ← me ctpFall "clear"; let _ ← me ctpFuncs "clear"; let _ ← rd ctpOs "name"; let _ ← ctpParam "c_char" "c_char_p"; let _ ← ctpParam "c_wchar" "c_wchar_p"; return V.none)) := refutedBy ctpReset_iff () ctpW
/-- The two functions are swapped. -/
theorem ctpReset_wrong3 : ¬Law (CtpReset) (fun a => (do let _ ← me ctpFall "clear"; let _ ← me ctpFuncs "clear"; let _ ← rd ctpOs "name"; let _ ← ctpParam "c_wchar" "c_char_p"; let _ ← ctpParam "c_char" "c_wchar_p"; return V.none)) := refutedBy ctpReset_iff () ctpW
theorem ctpReset_wrong4 : ¬Law (CtpReset) (fun a => sk "clear" (ctpReset a)) := refutedBy ctpReset_iff () ctpW
/-- The default mode is RTLD_GLOBAL. -/
theorem ctpLib_wrong1 : ¬Law (CtpLib) (fun a => ctpLib { a with mode := some (.int 256) }) := refutedBy ctpLib_iff (⟨.obj 5, st "n", none, none, none, none, none⟩) ctpW
/-- errno is kept by default. -/
theorem ctpLib_wrong2 : ¬Law (CtpLib) (fun a => ctpLib { a with errno := some (.bool true) }) := refutedBy ctpLib_iff (⟨.obj 5, st "n", none, none, none, none, none⟩) ctpW
/-- use_last_error is not looked at. -/
theorem ctpLib_wrong3 : ¬Law (CtpLib) (fun a => ctpLib { a with last := none }) := refutedBy ctpLib_iff ⟨.obj 5, st "n", none, none, none, some (.bool true), none⟩ ctpW
/-- handle is not handed on. -/
theorem ctpLib_wrong4 : ¬Law (CtpLib) (fun a => ctpLib { a with handle := none }) := refutedBy ctpLib_iff ⟨.obj 5, st "n", none, some (.int 3), none, none, none⟩ ctpW
/-- winmode is not handed on. -/
theorem ctpLib_wrong5 : ¬Law (CtpLib) (fun a => ctpLib { a with win := none }) := refutedBy ctpLib_iff ⟨.obj 5, st "n", none, none, none, none, some (.int 3)⟩ ctpW
/-- The name is used without os.fspath(). -/
theorem ctpLib_wrong6 : ¬Law (CtpLib) (fun a => argM "_load_library" (fun l => st "n" :: l.drop 1) (ctpLib a)) := refutedBy ctpLib_iff (⟨.obj 5, st "n", none, none, none, none, none⟩) ctpW
theorem ctpLib_wrong7 : ¬Law (CtpLib) (fun a => ns "_handle" (ctpLib a)) := refutedBy ctpLib_iff (⟨.obj 5, st "n", none, none, none, none, none⟩) ctpW
/-- An .fwork file is opened as a library. -/
theorem ctpLoad_wrong1 : ¬Law (CtpLoad) (fun a => (do let _ ← lift (setV a.1 "_name" a.2.1); let h ← fn "_dlopen" [a.2.1, a.2.2.1]; return h)) := refutedBy ctpLoad_iff (.obj 5, st "a.fwork", .int 0, .none, .none) ctpW
theorem ctpLoad_wrong2 : ¬Law (CtpLoad) (fun a => ns "_name" (ctpLoad a)) := refutedBy ctpLoad_iff (.obj 5, st "a.fwork", .int 0, .none, .none) ctpW
theorem ctpLoad_wrong3 : ¬Law (CtpLoad) (fun a => argF "_dlopen" (fun l => [l.getD 0 .none, .int 9]) (ctpLoad a)) := refutedBy ctpLoad_iff (.obj 5, st "a.fwork", .int 0, .none, .none) ctpW
/-- The name in the file keeps its blanks. -/
theorem ctpLoad_wrong4 : ¬Law (CtpLoad) (fun a => argM "join" (fun l => [l.getD 0 .none, st " y\n"]) (ctpLoad a)) := refutedBy ctpLoad_iff (.obj 5, st "a.fwork", .int 0, .none, .none) ctpW
/-- handle is not looked at. -/
theorem ctpLoad_wrong5 : ¬Law (CtpLoad) (fun a => ctpLoad (a.1, a.2.1, a.2.2.1, .none, a.2.2.2.2)) := refutedBy ctpLoad_iff (.obj 5, st "n", .int 0, .int 3, .none) ctpW
/-- The mode is the same on AIX. -/
theorem ctpLoad_wrong6 : ¬Law (CtpLoad) (fun a => hear "getattr" (.ok (st "linux")) (ctpLoad a)) := refutedBy ctpLoad_iff (.obj 5, st "n.a(m)", .int 1, .none, .none) (ctpW [("platform", .ok (st "aix"))])
/-- The handle is in decimal digits. -/
theorem ctpRepr_wrong1 : ¬Law (CtpRepr) (fun a => (do let _ ← ctpRepr a; return st "<C 'n', handle 255 at 0x10>")) := refutedBy ctpRepr_iff (.obj 5) ctpW
theorem ctpRepr_wrong2 : ¬Law (CtpRepr) (fun a => (do let _ ← ctpRepr a; return st "<C 'n', handle 0xff at 0x10>")) := refutedBy ctpRepr_iff (.obj 5) ctpW
/-- A handle below 0 keeps its sign. -/
theorem ctpRepr_wrong3 : ¬Law (CtpRepr) (fun a => (do let _ ← ctpRepr a; return st "<C 'n', handle -1 at 0x10>")) := refutedBy ctpRepr_iff (.obj 5) (ctpW [("_handle", .ok (.int (-1)))])
theorem ctpRepr_wrong4 : ¬Law (CtpRepr) (fun a => (do let _ ← ctpRepr a; return st "<C n, handle ff at 0x10>")) := refutedBy ctpRepr_iff (.obj 5) ctpW
/-- The function is looked for again each time. -/
theorem ctpLook_wrong1 : ¬Law (CtpLook) (fun a => sk "setattr" (ctpLook a)) := refutedBy ctpLook_iff (.obj 5, cs "f") ctpW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
