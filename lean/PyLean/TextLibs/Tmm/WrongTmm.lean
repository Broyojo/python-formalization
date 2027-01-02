import PyLean.TextLibs.Tmm.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/timeit.py, main(): wrong functions that the laws of Tmm/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- The laws for the arguments as one tuple -/
abbrev TmmMainL (p : Option V × Option V) := TmmMain p.1 p.2
abbrev TmmRunL (p : V × V × V × V × V) := TmmRun p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
abbrev TmmSayL (p : TmmLook × Int × F64) := TmmSay p.1 p.2.1 p.2.2
/-- A theme without colours, the options of a call without options, and two runs of 1.0 and 2.0 seconds -/
def tmmPlain (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("argv", .ok (Ut.listV [st "t", st "x"])), ("timeit", o 20), ("process", no), ("statement", .ok (Ut.listV [st "x"])), ("number", .ok (.int 2)), ("setup", .ok (Ut.listV [])), ("repeat", .ok (.int 5)), ("verbose", .ok (.int 0)), ("unit", .ok .none), ("code", .ok (.int 2)), ("path", o 21), ("stderr", o 22), ("warning", .ok (st "W"))]
  ++ ["reset", "punctuation", "timing", "best", "per_loop", "warning_worst", "warning_best"].map fun n => (n, .ok (st "")))
  (r ++ [("_colorize.can_colorize", [no]), ("_colorize.get_theme", [o 30]), ("argparse.ArgumentParser", [o 31]), ("parse_args", [o 32]), ("Timer", [o 33]), ("repeat", [.ok (Ut.listV [fltV (F64.ofInt 1), fltV (F64.ofInt 2)])]), ("autorange", [.ok (V.list [.int 5, fltV (F64.ofInt 1)])]), ("_wrap_timer", [o 34])])
/-- The same, where repeat of the Timer 33 is a method -/
def tmmW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := { tmmPlain r at_ with run := fun c s => if c.fn = cs "getattr" ∧ c.args = [.obj 33, st "repeat"] then (.ok (V.list [st "repeat"]), s.attrs) else (tmmPlain r at_).run c s }
/-- The number of loops is looked for. -/
def tmmAuto (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := tmmW r (at_ ++ [("number", .ok (.int 0))])
/-- One run is ten times as slow as the other one. -/
def tmmSlow : World := tmmW [("repeat", [.ok (Ut.listV [fltV (F64.ofInt 1), fltV (F64.ofInt 10)])])]
/-- An exception of the timing leaves main(). -/
def tmmBad : A := oops "ValueError" ["Exception"]

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
