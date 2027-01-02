import PyLean.TextLibs.Cod.Model
import PyLean.TextLibs.Hma.WrongHma

/-! Lib/code.py: wrong functions that the laws of Cod/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- A console in which two lines are read, and a SyntaxError that is handled, with the hook of sys as it was -/
def cdW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("locals", o 20), ("ps1", .ok (st ">>> ")), ("ps2", .ok (st "... ")), ("version", .ok (st "3")), ("platform", .ok (st "linux")), ("__class__", o 21), ("__name__", .ok (st "C")), ("local_exit", yes), ("exit", o 22), ("quit", o 23), ("stderr", o 24), ("excepthook", o 25), ("__excepthook__", o 25), ("tb_next", o 26), ("text", .ok .none), ("lineno", .ok (.int 2)), ("buffer", .ok (listV [st "a", st "b"])), ("filename", .ok (st "<console>")), ("name", .ok (st "exit")), ("eof", .ok (st "E"))])
  (r ++ [("compile", [o 30]), ("sys.exc_info", [.ok (V.list [cls "SyntaxError", .obj 32, .obj 33])]), ("issubclass", [yes]), ("with_traceback", [o 34]), ("raw_input", [.ok (st "x"), .ok (st "y"), oops "EOFError"]), ("push", [yes, no]), ("runsource", [no]), ("CommandCompiler", [o 35]), ("Quitter", [o 36, o 37]), ("traceback.format_exception", [.ok (listV [st "a", st "b"])]), ("input", [.ok (st "line")]), ("InteractiveConsole", [o 38]), ("SystemExit", [.ok (excObj (builtinX "SystemExit" []))])])
def cdHook : World := cdW [("excepthook", [oops "ValueError"])] [("excepthook", .ok (mth "excepthook"))]
/-- The same, where sys.__excepthook__ has a name too -/
def cdHook2 : World := cdW [("excepthook", [oops "ValueError"])] [("excepthook", .ok (mth "excepthook")), ("__excepthook__", .ok (mth "__excepthook__"))]
def cdS (s : T := cs "a\nb") : CodShowBy := ⟨me1, cls "SyntaxError", .obj 32, .obj 33, .str s⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
