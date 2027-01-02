import PyLean.TextLibs.Pos.WrongPos

/-! Lib/pathlib/_os.py: wrong functions that the laws of Pos/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem posWriter_wrong2 : ¬Law (PosWriter) (fun a => posSpecial "__open_writer__" "" " can't be opened for reading" a.1 [a.2]) := refutedBy posWriter_iff (.obj 5, st "w") (posW [] [("__open_writer__", oops "AttributeError")])
theorem posWriter_wrong3 : ¬Law (PosWriter) (fun a => posUpdater a) := refutedBy posWriter_iff (.obj 5, st "w") posW
theorem posUpdater_wrong1 : ¬Law (PosUpdater) (fun a => posSpecial "__open_updater__" "" " can't be opened for updating" a.1 []) := refutedBy posUpdater_iff (.obj 5, st "w") posW
theorem posUpdater_wrong2 : ¬Law (PosUpdater) (fun a => posSpecial "__open_updater__" "" " can't be opened for writing" a.1 [a.2]) := refutedBy posUpdater_iff (.obj 5, st "w") (posW [] [("__open_updater__", oops "AttributeError")])
theorem posUpdater_wrong3 : ¬Law (PosUpdater) (fun a => posWriter a) := refutedBy posUpdater_iff (.obj 5, st "w") posW
theorem posPath_wrong1 : ¬Law (PosPath) (fun a => me a "__vfspath__") := refutedBy posPath_iff (.obj 5) posW
/-- The text of os.fspath() -/
theorem posPath_wrong2 : ¬Law (PosPath) (fun a => posSpecial "__vfspath__" "expected str, bytes or os.PathLike object, not " "" a []) := refutedBy posPath_iff (.obj 5) (posW [] [("__vfspath__", oops "AttributeError")])
theorem posPath_wrong3 : ¬Law (PosPath) (fun a => (do let _ ← posPath a; return a)) := refutedBy posPath_iff (.obj 5) posW
theorem posPath_wrong4 : ¬Law (PosPath) (fun a => posSpecial "__fspath__" "expected JoinablePath object, not " "" a []) := refutedBy posPath_iff (.obj 5) posW
/-- The default is a binary mode. -/
theorem posOpen_wrong1 : ¬Law (PosOpen) (fun a => posOpen { a with mode := some (st "rb") }) := refutedBy posOpen_iff (⟨.obj 5, none, none, none, none, none⟩) posNo
theorem posOpen_wrong2 : ¬Law (PosOpen) (fun a => posOpen { a with mode := some (st "w") }) := refutedBy posOpen_iff (⟨.obj 5, none, none, none, none, none⟩) posNo
/-- A TypeError of open() comes out. -/
theorem posOpen_wrong3 : ¬Law (PosOpen) (fun a => (do let e ← fn "text_encoding" [.none]; fn "open" [a.obj, st "r", .int (-1), e, .none, .none])) := refutedBy posOpen_iff (⟨.obj 5, none, none, none, none, none⟩) posNo
/-- open() is not tried. -/
theorem posOpen_wrong4 : ¬Law (PosOpen) (fun a => posReader a.obj) := refutedBy posOpen_iff (⟨.obj 5, none, none, none, none, none⟩) posNo
/-- The encoding is lost. -/
theorem posOpen_wrong5 : ¬Law (PosOpen) (fun a => argF "TextIOWrapper" (fun l => [l.getD 0 .none, .none, l.getD 2 .none, l.getD 3 .none]) (posOpen a)) := refutedBy posOpen_iff (⟨.obj 5, none, none, none, none, none⟩) posNo
/-- A text mode gives a stream of bytes. -/
theorem posOpen_wrong6 : ¬Law (PosOpen) (fun a => sk "TextIOWrapper" (posOpen a)) := refutedBy posOpen_iff (⟨.obj 5, none, none, none, none, none⟩) posNo
/-- buffering is not looked at. -/
theorem posOpen_wrong7 : ¬Law (PosOpen) (fun a => posOpen { a with buffering := none }) := refutedBy posOpen_iff ⟨.obj 5, none, some (.int 0), none, none, none⟩ posNo
/-- A binary mode takes an encoding. -/
theorem posOpen_wrong8 : ¬Law (PosOpen) (fun a => posOpen { a with encoding := none }) := refutedBy posOpen_iff ⟨.obj 5, some (st "rb"), none, some (st "u"), none, none⟩ posNo
theorem posOpen_wrong9 : ¬Law (PosOpen) (fun a => posOpen { a with errors := none }) := refutedBy posOpen_iff ⟨.obj 5, some (st "rb"), none, none, some (st "u"), none⟩ posNo
theorem posOpen_wrong10 : ¬Law (PosOpen) (fun a => posOpen { a with newline := none }) := refutedBy posOpen_iff ⟨.obj 5, some (st "rb"), none, none, none, some (st "u")⟩ posNo
theorem posOpen_wrong11 : ¬Law (PosOpen) (fun a => posUpdater (a.obj, st "r")) := refutedBy posOpen_iff ⟨.obj 5, some (st "r+"), none, none, none, none⟩ posNo
/-- The updater gets the sign. -/
theorem posOpen_wrong12 : ¬Law (PosOpen) (fun a => argM "__open_updater__" (fun l => [l.getD 0 .none, st "+"]) (posOpen a)) := refutedBy posOpen_iff ⟨.obj 5, some (st "r+"), none, none, none, none⟩ posNo
/-- A mode is checked before open() is tried. -/
theorem posOpen_wrong13 : ¬Law (PosOpen) (fun a => (do let e ← fn "text_encoding" [.none]; fail (valueX (cs "invalid mode: rw")))) := refutedBy posOpen_iff ⟨.obj 5, some (st "rw"), none, none, none, none⟩ posW
/-- Nothing is asked. -/
theorem posDistinct_wrong1 : ¬Law (PosDistinct) (fun a => return .none) := refutedBy posDistinct_iff (.obj 5, .obj 6) posW
/-- A parent is allowed. -/
theorem posDistinct_wrong2 : ¬Law (PosDistinct) (fun a => (do let e ← lift (eqM a.1 a.2); let b ← lift (truthM e); if b = true then posSame "Source and target are the same path" a.1 a.2 else return V.none)) := refutedBy posDistinct_iff (.obj 5, .obj 6) (posW [("in", [yes])])
theorem posDistinct_wrong3 : ¬Law (PosDistinct) (fun a => posSame "Source and target are the same file" a.1 a.2) := refutedBy posDistinct_iff (.obj 5, .obj 6) (posW [("==", [yes])])
theorem posDistinct_wrong4 : ¬Law (PosDistinct) (fun a => posDistinct (a.2, a.1)) := refutedBy posDistinct_iff (.obj 5, .obj 6) posW
/-- The text of the other check -/
theorem posDistinct_wrong5 : ¬Law (PosDistinct) (fun a => (do let _ ← lift (eqM a.1 a.2); posSame "Source and target are the same file" a.1 a.2)) := refutedBy posDistinct_iff (.obj 5, .obj 6) (posW [("==", [yes])])
theorem posDifferent_wrong1 : ¬Law (PosDifferent) (fun a => return .none) := refutedBy posDifferent_iff (.obj 5, .obj 6) posW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
