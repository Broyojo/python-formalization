import PyLean.TextLibs.Rlc.WrongRlc

/-! Lib/rlcompleter.py: wrong functions that the laws of Rlc/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The namespace is not kept. -/
theorem rlcInit_wrong1 : ¬Law (fun a => RlcInit a (some (dictOf [(st "a", .int 1)]))) (fun a => rlcInit a none) := refutedBy rlcInit_iff (.obj 5) rlcW
theorem rlcInit_wrong2 : ¬Law (fun a => RlcInit a (some (dictOf [(st "a", .int 1)]))) (fun a => ns "namespace" (rlcInit a (some (dictOf [(st "a", .int 1)])))) := refutedBy rlcInit_iff (.obj 5) rlcW
theorem rlcInit_wrong3 : ¬Law (fun a => RlcInit a (some (dictOf [(st "a", .int 1)]))) (fun a => ns "use_main_ns" (rlcInit a (some (dictOf [(st "a", .int 1)])))) := refutedBy rlcInit_iff (.obj 5) rlcW
theorem rlcInit_wrong4 : ¬Law (fun a => RlcInit a (some (dictOf [(st "a", .int 1)]))) (fun a => fail (typeX (cs "namespace must be a dictionary"))) := refutedBy rlcInit_iff (.obj 5) rlcW
/-- Nothing is looked for. -/
theorem rlcComplete_wrong1 : ¬Law (RlcComplete) (fun a => rlcComplete { a with state := .int 1 }) := refutedBy rlcComplete_iff (⟨.obj 5, st "a", .int 0, true⟩) rlcW
theorem rlcComplete_wrong2 : ¬Law (RlcComplete) (fun a => rlcComplete { a with text := st "a.b" }) := refutedBy rlcComplete_iff (⟨.obj 5, st "a", .int 0, true⟩) rlcW
/-- Warnings are shown. -/
theorem rlcComplete_wrong3 : ¬Law (RlcComplete) (fun a => sk "warnings.catch_warnings" (rlcComplete a)) := refutedBy rlcComplete_iff (⟨.obj 5, st "a", .int 0, true⟩) rlcW
/-- The second one comes first. -/
theorem rlcComplete_wrong4 : ¬Law (RlcComplete) (fun a => (do let _ ← rlcComplete a; return st "b")) := refutedBy rlcComplete_iff (⟨.obj 5, st "a", .int 0, true⟩) rlcW
/-- Each call begins again. -/
theorem rlcComplete_wrong5 : ¬Law (RlcComplete) (fun a => rlcComplete { a with state := .int 0 }) := refutedBy rlcComplete_iff ⟨.obj 5, st "a", .int 1, true⟩ rlcW
/-- Behind the last one there is an error. -/
theorem rlcComplete_wrong6 : ¬Law (RlcComplete) (fun a => fail (builtinX "IndexError" ["LookupError"] (cs "list index out of range"))) := refutedBy rlcComplete_iff ⟨.obj 5, st "a", .int 2, true⟩ rlcW
/-- The names of __main__ are not read again. -/
theorem rlcComplete_wrong7 : ¬Law (RlcComplete) (fun a => ns "namespace" (rlcComplete a)) := refutedBy rlcComplete_iff (⟨.obj 5, st "a", .int 0, true⟩) (rlcW [] [("use_main_ns", .ok (.int 1))])
theorem rlcComplete_wrong8 : ¬Law (RlcComplete) (fun a => rlcComplete { a with readline := false }) := refutedBy rlcComplete_iff ⟨.obj 5, st " ", .int 0, true⟩ rlcW
theorem rlcComplete_wrong9 : ¬Law (RlcComplete) (fun a => return st "\t") := refutedBy rlcComplete_iff ⟨.obj 5, st " ", .int 1, false⟩ rlcW
theorem rlcPost_wrong1 : ¬Law (fun a => RlcPost a (st "f")) (fun a => return st "f") := refutedBy rlcPost_iff (.obj 7) rlcW
/-- No function is asked what it takes. -/
theorem rlcPost_wrong2 : ¬Law (fun a => RlcPost a (st "f")) (fun a => return st "f()") := refutedBy rlcPost_iff (.obj 7) rlcW
/-- A function without parameters is not closed. -/
theorem rlcPost_wrong3 : ¬Law (fun a => RlcPost a (st "f")) (fun a => (do let _ ← rlcPost a (st "f"); return st "f(")) := refutedBy rlcPost_iff (.obj 7) rlcW
theorem rlcPost_wrong4 : ¬Law (fun a => RlcPost a (st "f")) (fun a => (do let _ ← rlcPost a (st "f"); return st "f()")) := refutedBy rlcPost_iff (.obj 7) (rlcW [] [("parameters", .ok (.bool true))])
/-- A ValueError goes on. -/
theorem rlcPost_wrong5 : ¬Law (fun a => RlcPost a (st "f")) (fun a => (do let _ ← rlcPost a (st "f"); fail (valueX (cs "x")))) := refutedBy rlcPost_iff (.obj 7) (rlcW [("inspect.signature", [oops "ValueError"])])
/-- A TypeError is caught too. -/
theorem rlcPost_wrong6 : ¬Law (fun a => RlcPost a (st "f")) (fun a => return st "f(") := refutedBy rlcPost_iff (.obj 7) (rlcW [("inspect.signature", [oops "TypeError"])])
theorem rlcGlobal_wrong1 : ¬Law (fun a => RlcGlobal a (st "pr")) (fun a => rlcGlobal a (st "x")) := no_lawG rlcGlobal_iff [] 60 (.obj 5) rlcW s0 (by decide +kernel)
/-- Each name is given. -/
theorem rlcGlobal_wrong2 : ¬Law (fun a => RlcGlobal a (st "pr")) (fun a => rlcGlobal a (st "")) := no_lawG rlcGlobal_iff [] 60 (.obj 5) rlcW s0 (by decide +kernel)
/-- The builtins are left out. -/
theorem rlcGlobal_wrong3 : ¬Law (fun a => RlcGlobal a (st "pr")) (fun a => (do let _ ← rlcGlobal a (st "pr"); lift (newOf [st "z("]))) := no_lawG rlcGlobal_iff [] 60 (.obj 5) rlcW s0 (by decide +kernel)
theorem rlcGlobal_wrong4 : ¬Law (fun a => RlcGlobal a (st "pr")) (fun a => (do let _ ← rlcGlobal a (st "fi"); lift (newOf [st "finally "]))) := no_lawG rlcGlobal_iff [] 60 (.obj 5) rlcW s0 (by decide +kernel)
/-- The word is lost. -/
theorem rlcGlobal_wrong5 : ¬Law (fun a => RlcGlobal a (st "pr")) (fun a => argM "_callable_postfix" (·.take 1) (rlcGlobal a (st "pr"))) := no_lawG rlcGlobal_iff [] 60 (.obj 5) rlcW s0 (by decide +kernel)
/-- Names that begin with _ are shown. -/
theorem rlcAttr_wrong1 : ¬Law (RlcAttr) (fun a => rlcAttr { a with text := st "x._" }) := refutedBy rlcAttr_iff (⟨.obj 5, st "x.", id, kindName⟩) rlcW
theorem rlcAttr_wrong2 : ¬Law (RlcAttr) (fun a => rlcAttr { a with text := st "x" }) := refutedBy rlcAttr_iff (⟨.obj 5, st "x.", id, kindName⟩) rlcW
/-- The list is not sorted. -/
theorem rlcAttr_wrong3 : ¬Law (RlcAttr) (fun a => (do let _ ← rlcAttr a; lift (newOf [st "z(", st "y("]))) := no_lawG rlcAttr_iff [] 60 (⟨.obj 5, st "x.", id, kindName⟩) rlcW s0 (by decide +kernel)
/-- Another order of the set -/
theorem rlcAttr_wrong4 : ¬Law (RlcAttr) (fun a => rlcAttr { a with order := List.reverse }) := refutedBy rlcAttr_iff (⟨.obj 5, st "x.", id, kindName⟩) rlcW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
