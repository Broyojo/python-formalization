import PyLean.TextLibs.Tmt.WrongTmt

/-! Lib/timeit.py: wrong functions that the laws of Tmt/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem tmtReindent_wrong1 : ¬Law (TmtReindent) (fun a => return .str (tmtIndent (cs "a\nb") 8)) := refutedBy tmtReindent_iff (st "a\nb", .int 4) tmtW
/-- The first line is indented as well. -/
theorem tmtReindent_wrong2 : ¬Law (TmtReindent) (fun a => return st "    a\n    b") := refutedBy tmtReindent_iff (st "a\nb", .int 4) tmtW
theorem tmtReindent_wrong3 : ¬Law (TmtReindent) (fun a => return a.1) := refutedBy tmtReindent_iff (st "a\nb", .int 4) tmtW
/-- A source that is no text is not indented. -/
theorem tmtReindent_wrong4 : ¬Law (TmtReindent) (fun a => (do match a.1 with | .obj _ => me a.1 "replace" [st "\n", st "\n"] | _ => return a.1)) := refutedBy tmtReindent_iff (.obj 5, .int 4) tmtW
/-- An indent of None is none. -/
theorem tmtReindent_wrong5 : ¬Law (TmtReindent) (fun a => (do let r ← rd a.1 "replace"; app r [st "\n", st "\n"])) := refutedBy tmtReindent_iff (.obj 5, .none) tmtW
theorem tmtInit_wrong1 : ¬Law (TmtInit) (fun a => tmtInit { a with stmt := a.setup, setup := a.stmt }) := refutedBy tmtInit_iff (⟨.obj 5, some (st "x\ny"), some (st "u\nv"), none, none⟩) tmtW
theorem tmtInit_wrong2 : ¬Law (TmtInit) (fun a => tmtInit { a with setup := none }) := refutedBy tmtInit_iff (⟨.obj 5, some (st "x\ny"), some (st "u\nv"), none, none⟩) tmtW
/-- The names of the module are not there. -/
theorem tmtInit_wrong3 : ¬Law (TmtInit) (fun a => tmtInit { a with globals := some (dictOf []) }) := refutedBy tmtInit_iff (⟨.obj 5, some (st "x\ny"), some (st "u\nv"), none, none⟩) tmtW
theorem tmtInit_wrong4 : ¬Law (TmtInit) (fun a => argF "compile" (fun l => [l.getD 0 .none, st "<string>", l.getD 2 .none]) (tmtInit a)) := refutedBy tmtInit_iff (⟨.obj 5, some (st "x\ny"), some (st "u\nv"), none, none⟩) tmtW
theorem tmtInit_wrong5 : ¬Law (TmtInit) (fun a => argF "compile" (fun l => [l.getD 0 .none, l.getD 1 .none, st "eval"]) (tmtInit a)) := refutedBy tmtInit_iff (⟨.obj 5, some (st "x\ny"), some (st "u\nv"), none, none⟩) tmtW
/-- inner is put into the globals. -/
theorem tmtInit_wrong6 : ¬Law (TmtInit) (fun a => argF "exec" (fun l => [l.getD 0 .none, l.getD 1 .none, l.getD 1 .none]) (tmtInit a)) := refutedBy tmtInit_iff (⟨.obj 5, some (st "x\ny"), some (st "u\nv"), none, none⟩) tmtW
/-- Nothing is compiled. -/
theorem tmtInit_wrong7 : ¬Law (TmtInit) (fun a => sk "compile" (tmtInit a)) := refutedBy tmtInit_iff (⟨.obj 5, some (st "x\ny"), some (st "u\nv"), none, none⟩) tmtW
/-- The function is given. -/
theorem tmtInit_wrong8 : ¬Law (TmtInit) (fun a => (do let _ ← tmtInit a; rd a.self "inner")) := refutedBy tmtInit_iff (⟨.obj 5, some (st "x\ny"), some (st "u\nv"), none, none⟩) tmtW
theorem tmtInit_wrong9 : ¬Law (TmtInit) (fun a => tmtInit { a with timer := some (cls "time.time") }) := refutedBy tmtInit_iff (⟨.obj 5, some (st "x\ny"), some (st "u\nv"), none, none⟩) tmtW
/-- A function as stmt is not called. -/
theorem tmtInit_wrong10 : ¬Law (TmtInit) (fun a => tmtInit { a with stmt := some (st "pass") }) := refutedBy tmtInit_iff ⟨.obj 5, some (.obj 6), none, none, none⟩ tmtW
/-- A function as setup is not called. -/
theorem tmtInit_wrong11 : ¬Law (TmtInit) (fun a => tmtInit { a with setup := none }) := refutedBy tmtInit_iff ⟨.obj 5, none, some (.obj 6), none, none⟩ tmtW
theorem tmtInit_wrong12 : ¬Law (TmtInit) (fun a => (do let _ ← sets a.self "timer" tmtTimer; let _ ← fn "callable" [.obj 6]; fail (valueX (cs "stmt is neither a string nor callable")))) := refutedBy tmtInit_iff ⟨.obj 5, none, some (.obj 6), none, none⟩ (tmtW [("callable", [no])])
theorem tmtExc_wrong1 : ¬Law (TmtExc) (fun a => tmtExc { a with kw := [(cs "colorize", .bool true)] }) := refutedBy tmtExc_iff (⟨.obj 5, none, []⟩) tmtW
/-- The default of print_exc() of traceback is used for the colours. -/
theorem tmtExc_wrong2 : ¬Law (TmtExc) (fun a => argK "traceback.print_exc" (fun k => k.take 1) (tmtExc a)) := refutedBy tmtExc_iff (⟨.obj 5, none, []⟩) tmtW
/-- The file is lost. -/
theorem tmtExc_wrong3 : ¬Law (TmtExc) (fun a => argK "traceback.print_exc" (fun k => k.drop 1) (tmtExc a)) := refutedBy tmtExc_iff ⟨.obj 5, some (.obj 6), []⟩ tmtW
/-- The source is not stored. -/
theorem tmtExc_wrong4 : ¬Law (TmtExc) (fun a => (do let _ ← fn "traceback.print_exc" [] [(cs "file", .none), (cs "colorize", .bool false)]; return .none)) := refutedBy tmtExc_iff (⟨.obj 5, none, []⟩) tmtW
theorem tmtExc_wrong5 : ¬Law (TmtExc) (fun a => tmtExc { a with kw := [] }) := refutedBy tmtExc_iff ⟨.obj 5, none, [(cs "limit", .int 1)]⟩ tmtW
theorem tmtTimeit_wrong1 : ¬Law (TmtTimeit) (fun a => tmtTimeit (a.1, some (.int 1000))) := refutedBy tmtTimeit_iff (.obj 5, none) tmtW
/-- The collector runs. -/
theorem tmtTimeit_wrong2 : ¬Law (TmtTimeit) (fun a => sk "gc.disable" (tmtTimeit a)) := refutedBy tmtTimeit_iff (.obj 5, none) tmtW
/-- The collector stays off. -/
theorem tmtTimeit_wrong3 : ¬Law (TmtTimeit) (fun a => sk "gc.enable" (tmtTimeit a)) := refutedBy tmtTimeit_iff (.obj 5, none) tmtW
/-- The collector stays off after an exception. -/
theorem tmtTimeit_wrong4 : ¬Law (TmtTimeit) (fun a => sk "gc.enable" (tmtTimeit a)) := refutedBy tmtTimeit_iff (.obj 5, none) (tmtW [("", [oops "ValueError"])])
/-- The collector is always switched on. -/
theorem tmtTimeit_wrong5 : ¬Law (TmtTimeit) (fun a => (do let v ← tmtTimeit a; let _ ← fn "gc.enable"; return v)) := refutedBy tmtTimeit_iff (.obj 5, none) (tmtW [("gc.isenabled", [no])])
theorem tmtTimeit_wrong6 : ¬Law (TmtTimeit) (fun a => argF "itertools.repeat" (fun l => [l.getD 1 .none, l.getD 0 .none]) (tmtTimeit a)) := refutedBy tmtTimeit_iff (.obj 5, none) tmtW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
