import PyLean.TextLibs.Mf.Hook
import PyLean.TextLibs.Mf.WrongLoad

/-! Lib/modulefinder.py: wrong functions that the laws of Mf/Hook.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf

open PyLean PyLean.CoreLibs.Cli PyLean.Binary64
open PyLean.TextLibs.Bd (T)

def SafeHookL (p : V × SafeArgs → M V) : Prop := Obeys SafeHookAt p
def shW (hook : List A) (bad : A := no) : World := slW [("badmodules", o 6)] [("in", [bad]), ("import_hook", hook), ("msg", [.ok .none]), ("_add_badmodule", [.ok .none])]
def shA (l : List V := []) : V × SafeArgs := (me1, ⟨st "a", .obj 4, listV l, none⟩)
/-- A module that is known as missing is looked for again. -/
theorem safeHook_wrong1 : ¬SafeHookL (fun a => heard "in" no (safeHook a)) := wr safeHook_iff shA (shW [o 7] yes) (by decide +kernel)
/-- A SyntaxError goes on; it is reported as an ImportError; an ImportError goes on. -/
theorem safeHook_wrong2 : ¬SafeHookL (fun a => heard "import_hook" (o 7) (safeHook a)) := wr safeHook_iff shA (shW [oops "SyntaxError"]) (by decide +kernel)
theorem safeHook_wrong3 : ¬SafeHookL (fun a => giving "msg" (fun l => l.take 1 ++ (st "ImportError:" :: l.drop 2)) (safeHook a)) := wr safeHook_iff shA (shW [oops "SyntaxError"]) (by decide +kernel)
theorem safeHook_wrong4 : ¬SafeHookL (fun a => heard "import_hook" (o 7) (safeHook a)) := wr safeHook_iff shA (shW [oops "ImportError"]) (by decide +kernel)
/-- level is 0 when it is left out; it is dropped. -/
theorem safeHook_wrong5 : ¬SafeHookL (fun a => safeHook (a.1, { a.2 with level := some (dflt a.2.level (.int 0)) })) := wr safeHook_iff shA (shW [o 7]) (by decide +kernel)
theorem safeHook_wrong6 : ¬SafeHookL (fun a => safeHook (a.1, { a.2 with level := none })) := wr safeHook_iff (me1, ⟨st "a", .obj 4, .none, some (.int 0)⟩) (shW [o 7]) (by decide +kernel)
/-- fromlist is dropped. -/
theorem safeHook_wrong7 : ¬SafeHookL (fun a => safeHook (a.1, { a.2 with fromlist := .none })) := wr safeHook_iff (shA [st "b"]) (shW [o 7, o 8]) (by decide +kernel)
/-- The short name is the one that is missing. -/
theorem safeHook_wrong8 : ¬SafeHookL (fun a => giving "_add_badmodule" (fun l => a.2.name :: l.drop 1) (safeHook a)) := wr safeHook_iff (shA [st "b"]) (shW [o 7, oops "ImportError"]) (by decide +kernel)

def DetermineParentL (p : V × V × Option V → M V) : Prop := Obeys DetermineParentAt p
/-- The caller 4, with its name; modules[...] is m. -/
def dpW (name : String) (path : A := .ok .none) (m : A := o 4) : World := slW [("__name__", txt name), ("__path__", path), ("modules", o 5)] [("[]", [m])]
def dpA (l : Option V := none) : V × V × Option V := (me1, .obj 4, l)
/-- level is 0 when it is left out. -/
theorem determineParent_wrong1 : ¬DetermineParentL (fun a => determineParent (a.1, a.2.1, some (dflt a.2.2 (.int 0)))) := wr determineParent_iff dpA (dpW "a" (o 8)) (by decide +kernel)
/-- An absolute import has a parent. -/
theorem determineParent_wrong2 : ¬DetermineParentL (fun a => determineParent (a.1, a.2.1, none)) := wr determineParent_iff (dpA (some (.int 0))) (dpW "a" (o 8)) (by decide +kernel)
/-- A package counts as one level more. -/
theorem determineParent_wrong3 : ¬DetermineParentL (fun a => seenAs "__path__" (.ok .none) (determineParent a)) := wr determineParent_iff (dpA (some (.int 1))) (dpW "a.b" (o 8)) (by decide +kernel)
/-- An import that is too deep gives no parent. -/
theorem determineParent_wrong4 : ¬DetermineParentL (fun a => passes "ImportError" (determineParent a)) := wr determineParent_iff (dpA (some (.int 3))) (dpW "a.b") (by decide +kernel)
/-- The parent is not checked to be the caller. -/
theorem determineParent_wrong5 : ¬DetermineParentL (fun a => passes "AssertionError" (determineParent a)) := wr determineParent_iff (dpA (some (.int 1))) (dpW "a" (o 8) (o 3)) (by decide +kernel)
/-- Two levels up are one. -/
theorem determineParent_wrong6 : ¬DetermineParentL (fun a => determineParent (a.1, a.2.1, some (.int 1))) := wr determineParent_iff (dpA (some (.int 2))) (dpW "a.b.c") (by decide +kernel)
/-- The caller itself is given. -/
theorem determineParent_wrong7 : ¬DetermineParentL (fun a => do let _ ← determineParent a; return a.2.1) := wr determineParent_iff (dpA (some (.int 1))) (dpW "a.b" (m := o 3)) (by decide +kernel)
/-- A level 2.0 is taken for 2. -/
theorem determineParent_wrong8 : ¬DetermineParentL (fun a => determineParent (a.1, a.2.1, some (.int 2))) := wr determineParent_iff (dpA (some (fltV (F64.ofInt 2)))) (dpW "a.b.c") (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf
