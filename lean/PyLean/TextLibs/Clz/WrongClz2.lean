import PyLean.TextLibs.Clz.WrongClz

/-! Lib/_colorize.py: wrong functions that the laws of Clz/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem clzBare_wrong4 : ¬Law (ClzBare) (fun a => (do let _ ← clzBare a; return a)) := refutedBy clzBare_iff (.obj 5) clzW
/-- The file is not handed on. -/
theorem clzColors_wrong1 : ¬Law (fun a => ClzColors (some a) (some (.obj 9))) (fun a => clzColors (some a) none) := refutedBy clzColors_iff (.bool false) clzW
theorem clzColors_wrong2 : ¬Law (fun a => ClzColors (some a) (some (.obj 9))) (fun a => fn "ANSIColors" []) := refutedBy clzColors_iff (.bool false) clzW
theorem clzColors_wrong3 : ¬Law (fun a => ClzColors (some a) (some (.obj 9))) (fun a => (do let _ ← clzColors (some a) (some (.obj 9)); fn "ANSIColors" [])) := refutedBy clzColors_iff (.bool false) clzW
theorem clzColors_wrong4 : ¬Law (fun a => ClzColors (some a) (some (.obj 9))) (fun a => return cls "NoColors") := refutedBy clzColors_iff (.bool true) clzW
theorem clzDecolor_wrong1 : ¬Law (ClzDecolor id) (fun a => return a) := no_lawG clzDecolor_iff [] 60 (.str (27 :: cs "[1ma" ++ 27 :: cs "[0m")) clzW s0 (by decide +kernel)
/-- A blank is put in. -/
theorem clzDecolor_wrong2 : ¬Law (ClzDecolor id) (fun a => return st "a ") := no_lawG clzDecolor_iff [] 60 (.str (27 :: cs "[1ma" ++ 27 :: cs "[0m")) clzW s0 (by decide +kernel)
/-- Only the first code goes. -/
theorem clzDecolor_wrong3 : ¬Law (ClzDecolor id) (fun a => return .str (cs "a" ++ 27 :: cs "[0m")) := no_lawG clzDecolor_iff [] 60 (.str (27 :: cs "[1ma" ++ 27 :: cs "[0m")) clzW s0 (by decide +kernel)
theorem clzDecolor_wrong4 : ¬Law (ClzDecolor id) (fun a => return st "") := no_lawG clzDecolor_iff [] 60 .none clzW s0 (by decide +kernel)
/-- What is left is not looked at again for a code that comes later. -/
theorem clzDecolor_wrong5 : ¬Law (ClzDecolor id) (fun a => return .str (27 :: cs "[0m")) := no_lawG clzDecolor_iff [] 60 (.str (27 :: cs "[3" ++ 27 :: cs "[0m1m" ++ cs "")) clzW s0 (by decide +kernel)
/-- sys.stdout is asked. -/
theorem clzCan_wrong1 : ¬Law (fun a => ClzCan a (some (.obj 9))) (fun a => clzCan a none) := refutedBy clzCan_iff (.bool true) clzW
theorem clzCan_wrong2 : ¬Law (fun a => ClzCan a (some (.obj 9))) (fun a => clzCan (.bool false) (some (.obj 9))) := refutedBy clzCan_iff (.bool true) clzW
theorem clzCan_wrong3 : ¬Law (fun a => ClzCan a (some (.obj 9))) (fun a => (do let _ ← clzCan a (some (.obj 9)); return .bool false)) := refutedBy clzCan_iff (.bool true) clzW
/-- NO_COLOR=0 is no color. -/
theorem clzCan_wrong4 : ¬Law (fun a => ClzCan a (some (.obj 9))) (fun a => (do let _ ← clzCan a (some (.obj 9)); return .bool true)) := refutedBy clzCan_iff (.bool true) (clzW [("os.environ.get", [.ok .none, .ok .none, .ok (st "0")])])
theorem clzCan_wrong5 : ¬Law (fun a => ClzCan a (some (.obj 9))) (fun a => (do let _ ← clzCan a (some (.obj 9)); return .bool true)) := refutedBy clzCan_iff (.bool true) (clzW [("os.environ.get", [.ok (st "0")])])
/-- A file without a number is an error. -/
theorem clzCan_wrong6 : ¬Law (fun a => ClzCan a (some (.obj 9))) (fun a => (do let _ ← clzCan a (some (.obj 9)); fail (builtinX "OSError" [] (cs "x")))) := refutedBy clzCan_iff (.bool true) (clzW [("fileno", [oops "OSError"])])
theorem clzCan_wrong7 : ¬Law (fun a => ClzCan a (some (.obj 9))) (fun a => (do let _ ← clzCan a (some (.obj 9)); return .bool false)) := refutedBy clzCan_iff (.bool true) (clzW [("fileno", [oops "OSError"])])
theorem clzCan_wrong8 : ¬Law (fun a => ClzCan a (some (.obj 9))) (fun a => sk "import" (clzCan a (some (.obj 9)))) := refutedBy clzCan_iff (.bool true) (clzW [("import", [oops "ImportError"])] [("platform", .ok (st "win32"))])
/-- A dumb terminal has colors. -/
theorem clzCan_wrong9 : ¬Law (fun a => ClzCan a (some (.obj 9))) (fun a => (do let _ ← clzCan a (some (.obj 9)); return .bool true)) := refutedBy clzCan_iff (.bool true) (clzW [("os.environ.get", [.ok .none, .ok .none, .ok .none, .ok .none, .ok (st "dumb")])])
theorem clzPick_wrong1 : ¬Law (ClzPick (.obj 8)) (fun a => (do let _ ← clzPick (.obj 8) a; return .obj 8)) := refutedBy clzPick_iff (⟨some (.obj 9), none, none⟩) clzW
theorem clzPick_wrong2 : ¬Law (ClzPick (.obj 8)) (fun a => clzPick (.obj 8) { a with file := none }) := refutedBy clzPick_iff (⟨some (.obj 9), none, none⟩) clzW
/-- force_no_color comes first. -/
theorem clzPick_wrong3 : ¬Law (ClzPick (.obj 8)) (fun a => return cls "theme_no_color") := refutedBy clzPick_iff ⟨some (.obj 9), some (.bool true), some (.bool true)⟩ clzW
theorem clzPick_wrong4 : ¬Law (ClzPick (.obj 8)) (fun a => clzPick (.obj 8) { a with plain := none }) := refutedBy clzPick_iff ⟨some (.obj 9), none, some (.bool true)⟩ clzW
/-- Nothing is kept. -/
theorem clzTake_wrong1 : ¬Law (ClzTake) (fun a => ns "_theme" (clzTake a)) := refutedBy clzTake_iff (.obj 8) clzW
theorem clzTake_wrong2 : ¬Law (ClzTake) (fun a => (do let _ ← clzTake a; return a)) := refutedBy clzTake_iff (.obj 8) clzW
/-- Anything is taken. -/
theorem clzTake_wrong3 : ¬Law (ClzTake) (fun a => (do let _ ← sets (cls "_colorize") "_theme" a; return .none)) := refutedBy clzTake_iff (.obj 8) clzW
/-- Another object is left out silently. -/
theorem clzTake_wrong4 : ¬Law (ClzTake) (fun a => (do let _ ← fn "isinstance" [a, cls "Theme"]; return .none)) := refutedBy clzTake_iff (.obj 8) (clzW [("isinstance", [.ok (.bool false)])])
theorem clzTake_wrong5 : ¬Law (ClzTake) (fun a => fail (typeX (cs "Expected Theme object, found None"))) := refutedBy clzTake_iff .none clzW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
