import PyLean.TextLibs.Cod.WrongCod

/-! Lib/code.py: wrong functions that the laws of Cod/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- locals is not looked at. -/
theorem codInit_wrong1 : ¬Law (CodInit) (fun a => codInit (a.1, some .none)) := refutedBy codInit_iff (me1, some (.obj 5)) cdW
theorem codInit_wrong2 : ¬Law (CodInit) (fun a => ns "compile" (codInit a)) := refutedBy codInit_iff (me1, none) cdW
/-- An empty dict is the default. -/
theorem codInit_wrong3 : ¬Law (CodInit) (fun a => setTo "locals" (dictOf []) (codInit a)) := refutedBy codInit_iff (me1, none) cdW
theorem codInit_wrong4 : ¬Law (CodInit) (fun a => andV me1 (codInit a)) := refutedBy codInit_iff (me1, none) cdW
/-- symbol is not given on. -/
theorem codSource_wrong1 : ¬Law (CodSource) (fun a => argM "compile" (·.take 2) (codSource a)) := refutedBy codSource_iff (⟨me1, st "x", none, none⟩) cdW
theorem codSource_wrong2 : ¬Law (CodSource) (fun a => sk "runcode" (codSource a)) := refutedBy codSource_iff (⟨me1, st "x", none, none⟩) cdW
/-- Another default of filename -/
theorem codSource_wrong3 : ¬Law (CodSource) (fun a => codSource { a with file := some (st "<console>") }) := refutedBy codSource_iff (⟨me1, st "x", none, none⟩) cdW
theorem codSource_wrong4 : ¬Law (CodSource) (fun a => (do let _ ← codSource a; return .bool true)) := refutedBy codSource_iff (⟨me1, st "x", none, none⟩) cdW
/-- It is handled like an Exception. -/
theorem codSource_wrong5 : ¬Law (CodSource) (fun a => passL "KeyboardInterrupt" (codSource a)) := refutedBy codSource_iff (⟨me1, st "x", none, none⟩) (cdW [("compile", [.error ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩])])
/-- The exception is dropped. -/
theorem codRun_wrong1 : ¬Law (CodRun) (fun a => sk "showtraceback" (codRun a)) := refutedBy codRun_iff (me1, .obj 3) (cdW [("exec", [oops "ValueError"])])
theorem codRun_wrong2 : ¬Law (CodRun) (fun a => andV me1 (codRun a)) := refutedBy codRun_iff (me1, .obj 3) (cdW [("exec", [oops "ValueError"])])
theorem codRun_wrong3 : ¬Law (CodRun) (fun a => fn "exec" [a.2, .obj 20]) := refutedBy codRun_iff (me1, .obj 3) (cdW [("exec", [oops "ValueError"])])
/-- A SystemExit ends here. -/
theorem codRun_wrong4 : ¬Law (CodRun) (fun a => passL "SystemExit" (codRun a)) := refutedBy codRun_iff (me1, .obj 3) (cdW [("exec", [oops "SystemExit"])])
theorem codSyntax_wrong1 : ¬Law (CodSyntax) (fun a => ns "filename" (codSyntax a)) := refutedBy codSyntax_iff (⟨me1, some (st "F"), [(cs "source", st "x")]⟩) cdW
/-- source is not given on. -/
theorem codSyntax_wrong2 : ¬Law (CodSyntax) (fun a => codSyntax { a with more := [] }) := refutedBy codSyntax_iff (⟨me1, some (st "F"), [(cs "source", st "x")]⟩) cdW
theorem codSyntax_wrong3 : ¬Law (CodSyntax) (fun a => codSyntax { a with file := none }) := refutedBy codSyntax_iff (⟨me1, some (st "F"), [(cs "source", st "x")]⟩) cdW
/-- The traceback is shown. -/
theorem codSyntax_wrong4 : ¬Law (CodSyntax) (fun a => argM "_showtraceback" (fun l => l.take 2 ++ [.obj 33, st "x"]) (codSyntax a)) := refutedBy codSyntax_iff (⟨me1, some (st "F"), [(cs "source", st "x")]⟩) cdW
/-- The frame of this module is shown, too. -/
theorem codTrace_wrong1 : ¬Law (CodTrace) (fun a => argM "_showtraceback" (fun l => l.take 2 ++ [.obj 33, st ""]) (codTrace a)) := refutedBy codTrace_iff me1 cdW
theorem codTrace_wrong2 : ¬Law (CodTrace) (fun a => sk "_showtraceback" (codTrace a)) := refutedBy codTrace_iff me1 cdW
theorem codTrace_wrong3 : ¬Law (CodTrace) (fun a => andV me1 (codTrace a)) := refutedBy codTrace_iff me1 cdW
theorem codShow_wrong1 : ¬Law (CodShow) (fun a => ns "last_exc" (codShow a)) := refutedBy codShow_iff (cdS) cdW
/-- The line is not filled in. -/
theorem codShow_wrong2 : ¬Law (CodShow) (fun a => ns "text" (codShow a)) := refutedBy codShow_iff (cdS) cdW
/-- The line before it -/
theorem codShow_wrong3 : ¬Law (CodShow) (fun a => setTo "text" (st "a") (codShow a)) := refutedBy codShow_iff (cdS) cdW
theorem codShow_wrong4 : ¬Law (CodShow) (fun a => codShow { a with source := st "" }) := refutedBy codShow_iff (cdS) cdW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
