import PyLean.TextLibs.Txp.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/curses/textpad.py: wrong functions that the laws of Txp/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- A window with the lines 0 to 3 and the columns 0 to 8, and the cursor in line 1 and column 2. -/
def txpW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("win", o 20), ("maxy", .ok (.int 3)), ("maxx", .ok (.int 8)), ("insert_mode", .ok (.bool false)), ("stripspaces", .ok (.int 1)), ("encoding", .ok (st "utf-8"))])
  (r ++ [("getmaxyx", [.ok (V.list [.int 4, .int 9])]), ("getyx", [.ok (V.list [.int 1, .int 2])]), ("bytes", [o 30]), ("decode", [.ok (st "a")]), ("instr", [o 31]), ("[]", [.ok (.int 97)]), ("inch", [.ok (.int 2097249)]), ("_decode", [.ok (st "a")]), ("_char_at", [.ok (st " "), .ok (st "b"), .ok (st " ")]), ("_cell_at", [.ok (.int 98)]), ("_isprint", [.ok (.bool false)]), ("_printable_key", [.ok (.bool false)]), ("_end_of_line", [.ok (.int 1)]), ("do_command", [.ok (.int 1), .ok (.int 0)]), ("getch", [.ok (.int 97)]), ("gather", [.ok (st "t")]), ("curses.newwin", [o 40]), ("Textbox", [o 41]), ("edit", [.ok (st "t")])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
