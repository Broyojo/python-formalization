import PyLean.TextLibs.Cod.WrongCod

/-! Lib/code.py: wrong functions that the laws of Cod/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- A SystemExit goes no further without local_exit. -/
theorem codTalk_wrong8 : ¬Law (CodTalk) (fun a => passL "SystemExit" (codTalk a)) := refutedBy codTalk_iff (⟨me1, none, none⟩) (cdW [("push", [oops "SystemExit"])] [("local_exit", no)])
theorem codPush_wrong1 : ¬Law (CodPush) (fun a => sk "append" (codPush a)) := refutedBy codPush_iff (⟨me1, st "b", none, none⟩) cdW
theorem codPush_wrong2 : ¬Law (CodPush) (fun a => sk "resetbuffer" (codPush a)) := refutedBy codPush_iff (⟨me1, st "b", none, none⟩) cdW
theorem codPush_wrong3 : ¬Law (CodPush) (fun a => codPush { a with file := some (st "<input>") }) := refutedBy codPush_iff (⟨me1, st "b", none, none⟩) cdW
theorem codPush_wrong4 : ¬Law (CodPush) (fun a => codPush { a with symbol := some (st "exec") }) := refutedBy codPush_iff (⟨me1, st "b", none, none⟩) cdW
theorem codPush_wrong5 : ¬Law (CodPush) (fun a => andV (.bool true) (codPush a)) := refutedBy codPush_iff (⟨me1, st "b", none, none⟩) cdW
theorem codInput_wrong1 : ¬Law (CodInput) (fun a => fn "input" []) := refutedBy codInput_iff (me1, none) cdW
theorem codInput_wrong2 : ¬Law (CodInput) (fun a => andV (st "") (codInput a)) := refutedBy codInput_iff (me1, none) cdW
theorem codInput_wrong3 : ¬Law (CodInput) (fun a => codInput (a.1, none)) := refutedBy codInput_iff (me1, some (st "? ")) cdW
theorem codQuitter_wrong1 : ¬Law (CodQuitter) (fun a => ns "name" (codQuitter a)) := refutedBy codQuitter_iff (me1, st "exit") cdW
theorem codQuitter_wrong2 : ¬Law (CodQuitter) (fun a => setTo "eof" (st "Ctrl-Z plus Return") (codQuitter a)) := refutedBy codQuitter_iff (me1, st "exit") cdW
theorem codQuitter_wrong3 : ¬Law (CodQuitter) (fun a => setTo "eof" (st "Ctrl-D (i.e. EOF)") (codQuitter a)) := refutedBy codQuitter_iff (me1, st "exit") (cdW [] [("platform", .ok (st "win32"))])
theorem codRepr_wrong1 : ¬Law (CodRepr) (fun a => return st "Use exit or Ctrl-D (i.e. EOF) to exit") := refutedBy codRepr_iff me1 cdW
theorem codRepr_wrong2 : ¬Law (CodRepr) (fun a => rd a "name") := refutedBy codRepr_iff me1 cdW
theorem codRepr_wrong3 : ¬Law (CodRepr) (fun a => return st "") := refutedBy codRepr_iff me1 cdW
theorem codCall_wrong1 : ¬Law (CodCall) (fun a => return .none) := refutedBy codCall_iff (me1, some (.int 3)) cdW
/-- The code is dropped. -/
theorem codCall_wrong2 : ¬Law (CodCall) (fun a => argF "SystemExit" (fun _ => [.none]) (codCall a)) := refutedBy codCall_iff (me1, some (.int 3)) cdW
theorem codCall_wrong3 : ¬Law (CodCall) (fun a => passL "SystemExit" (codCall a)) := refutedBy codCall_iff (me1, some (.int 3)) cdW
theorem codTop_wrong1 : ¬Law (CodTop) (fun a => sk "import" (codTop a)) := refutedBy codTop_iff (⟨none, none, none, none, none⟩) cdW
theorem codTop_wrong2 : ¬Law (CodTop) (fun a => codTop { a with read := none }) := refutedBy codTop_iff ⟨none, some (.obj 5), none, none, none⟩ cdW
theorem codTop_wrong3 : ¬Law (CodTop) (fun a => codTop { a with exit := some (.bool true) }) := refutedBy codTop_iff (⟨none, none, none, none, none⟩) cdW
theorem codTop_wrong4 : ¬Law (CodTop) (fun a => passL "ImportError" (codTop a)) := refutedBy codTop_iff (⟨none, none, none, none, none⟩) (cdW [("interact", [oops "ImportError"])])
theorem codTop_wrong5 : ¬Law (CodTop) (fun a => sk "interact" (codTop a)) := refutedBy codTop_iff (⟨none, none, none, none, none⟩) cdW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
