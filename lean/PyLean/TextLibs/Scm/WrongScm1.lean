import PyLean.TextLibs.Scm.WrongScm

/-! Lib/sysconfig/__main__.py: wrong functions that the laws of Scm/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- Nothing is read. -/
theorem scmMake_wrong1 : ¬Law (ScmMake []) (fun a => (do let _ ← scmMake [] a; return dictOf [])) := refutedBy scmMake_iff (⟨.obj 9, none, none⟩) scmW
/-- Names are not resolved. -/
theorem scmMake_wrong2 : ¬Law (ScmMake []) (fun a => (do let _ ← scmMake [] a; return dictOf [(st "AB", st "$(CD)x"), (st "CD", .int 1)])) := refutedBy scmMake_iff (⟨.obj 9, none, none⟩) scmW
/-- A number stays a text. -/
theorem scmMake_wrong3 : ¬Law (ScmMake []) (fun a => (do let _ ← scmMake [] a; return dictOf [(st "AB", st "1x"), (st "CD", st "1")])) := refutedBy scmMake_iff (⟨.obj 9, none, none⟩) scmW
/-- The default of keep_unresolved is False. -/
theorem scmMake_wrong4 : ¬Law (ScmMake []) (fun a => scmMake [] { a with keep := some (.bool false) }) := refutedBy scmMake_iff (⟨.obj 9, none, none⟩) (scmW (scmLines ["AB=a$/b"]))
/-- Another file is read. -/
theorem scmMake_wrong5 : ¬Law (ScmMake []) (fun a => argF "open" (fun _ => [.obj 8]) (scmMake [] a)) := refutedBy scmMake_iff (⟨.obj 9, none, none⟩) scmW
/-- The unknown name is not in the answer. -/
theorem scmMake_wrong6 : ¬Law (ScmMake []) (fun a => (do let _ ← scmMake [] a; return dictOf [(st "AB", st "")])) := refutedBy scmMake_iff (⟨.obj 9, none, none⟩) (scmW (scmLines ["AB=$(HOME)"]))
/-- The environment comes first. -/
theorem scmMake_wrong7 : ¬Law (ScmMake []) (fun a => (do let _ ← scmMake [(cs "CD", cs "q")] a; return dictOf [(st "AB", st "qx"), (st "CD", .int 1)])) := refutedBy scmMake_iff (⟨.obj 9, none, none⟩) scmW
/-- CFLAGS is not added. -/
theorem scmMake_wrong8 : ¬Law (ScmMake []) (fun a => (do let _ ← scmMake [] a; return dictOf [(st "PY_CFLAGS", st "-g")])) := refutedBy scmMake_iff (⟨.obj 9, none, none⟩) (scmW (scmLines ["PY_CFLAGS=-g"]))
/-- The members are not sorted. -/
theorem scmShow_wrong1 : ¬Law (fun a => ScmShow a (.obj 9)) (fun a => (do let _ ← fn "print" [st "{"] [(cs "file", .obj 9)]; let _ ← fn "print" [st "    'b': 1,"] [(cs "file", .obj 9)]; let _ ← fn "print" [st "    'a': 'x',"] [(cs "file", .obj 9)]; let _ ← fn "print" [st "}"] [(cs "file", .obj 9)]; return .none)) := refutedBy scmShow_iff (dictOf [(st "b", .int 1), (st "a", st "x")]) scmW
/-- The stream is not used. -/
theorem scmShow_wrong2 : ¬Law (fun a => ScmShow a (.obj 9)) (fun a => scmShow a .none) := refutedBy scmShow_iff (dictOf [(st "b", .int 1), (st "a", st "x")]) scmW
theorem scmShow_wrong3 : ¬Law (fun a => ScmShow a (.obj 9)) (fun a => (do let _ ← fn "print" [st "{"] [(cs "file", .obj 9)]; let _ ← fn "print" [st "}"] [(cs "file", .obj 9)]; return .none)) := refutedBy scmShow_iff (dictOf [(st "b", .int 1), (st "a", st "x")]) scmW
/-- str() in the place of repr() -/
theorem scmShow_wrong4 : ¬Law (fun a => ScmShow a (.obj 9)) (fun a => (do let _ ← fn "print" [st "{"] [(cs "file", .obj 9)]; let _ ← fn "print" [st "    a: x,"] [(cs "file", .obj 9)]; let _ ← fn "print" [st "    b: 1,"] [(cs "file", .obj 9)]; let _ ← fn "print" [st "}"] [(cs "file", .obj 9)]; return .none)) := refutedBy scmShow_iff (dictOf [(st "b", .int 1), (st "a", st "x")]) scmW
theorem scmDir_wrong1 : ¬Law (ScmDir) (fun a => (do let _ ← scmDir a; return st "build/lib.linux-3.15")) := refutedBy scmDir_iff () scmW
theorem scmDir_wrong2 : ¬Law (ScmDir) (fun a => (do let _ ← scmDir a; return st "build/lib.3.15-linux-pydebug")) := refutedBy scmDir_iff () scmW
/-- The number 1 is as good as the text. -/
theorem scmDir_wrong3 : ¬Law (ScmDir) (fun a => (do let _ ← scmDir a; return st "build/lib.linux-3.15-pydebug")) := refutedBy scmDir_iff () (scmW [("get_config_var", [.ok (.int 1)])])
theorem scmJson_wrong1 : ¬Law (ScmJson) (fun a => (do let _ ← scmJson a; return st "_sysconfigdata_x.json")) := refutedBy scmJson_iff () scmW
theorem scmJson_wrong2 : ¬Law (ScmJson) (fun a => (do let _ ← scmJson a; return st "_sysconfig_vars_x")) := refutedBy scmJson_iff () scmW
/-- Another name is taken. -/
theorem scmJson_wrong3 : ¬Law (ScmJson) (fun a => (do let _ ← fn "_get_sysconfigdata_name"; return st "x.json")) := refutedBy scmJson_iff () (scmW [("_get_sysconfigdata_name", [.ok (st "x")])])
theorem scmAll_wrong1 : ¬Law (ScmAll) (fun a => sk "_get_pybuilddir" (scmAll a)) := refutedBy scmAll_iff false scmW
/-- A directory that is there is an error. -/
theorem scmAll_wrong2 : ¬Law (ScmAll) (fun a => argK "os.makedirs" (fun _ => []) (scmAll a)) := refutedBy scmAll_iff false scmW
theorem scmAll_wrong3 : ¬Law (ScmAll) (fun a => argF "json.dump" (fun _ => [.obj 40, .obj 36]) (scmAll a)) := refutedBy scmAll_iff false scmW
/-- BLDSHARED is replaced also for an installed Python. -/
theorem scmAll_wrong4 : ¬Law (ScmAll) (fun a => scmAll true) := refutedBy scmAll_iff false scmW
theorem scmAll_wrong5 : ¬Law (ScmAll) (fun a => (do let _ ← scmAll a; return .obj 41)) := refutedBy scmAll_iff false scmW
/-- The OSError of the makefile goes on as it is. -/
theorem scmAll_wrong6 : ¬Law (ScmAll) (fun a => (do match ← tryL (scmAll a) ["OSError"] with | .inl _ => fail (builtinX "OSError" [] (cs "x")) | .inr v => return v)) := refutedBy scmAll_iff false (scmW [("_parse_makefile", [oops "OSError"])])
theorem scmAll_wrong7 : ¬Law (ScmAll) (fun a => argM "write" (fun l => l.map fun _ => st "") (scmAll a)) := refutedBy scmAll_iff false scmW
theorem scmDump_wrong1 : ¬Law (ScmDump (st "T")) (fun a => scmDump (st "U") a) := refutedBy scmDump_iff (dictOf [(st "b", .int 1), (st "a", st "x")]) scmW
/-- The title is left out. -/
theorem scmDump_wrong2 : ¬Law (ScmDump (st "T")) (fun a => (do let _ ← fn "print" [st "\ta = \"x\""]; let _ ← fn "print" [st "\tb = \"1\""]; return .none)) := refutedBy scmDump_iff (dictOf [(st "b", .int 1), (st "a", st "x")]) scmW
/-- The title is shown for an empty dict. -/
theorem scmDump_wrong3 : ¬Law (ScmDump (st "T")) (fun a => (do let _ ← fn "print" [st "T: "]; return .none)) := refutedBy scmDump_iff (dictOf []) scmW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
