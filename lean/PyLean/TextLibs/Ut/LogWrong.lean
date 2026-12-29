import PyLean.TextLibs.Ut.UtilWrong
import PyLean.TextLibs.Ut.Log

/-! The laws of Lib/unittest/_log.py, and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def lgNs : List String := ["self.watcher.records", "self.watcher.output", "self.watcher", "self.test_case", "self.logger_name", "self.level", "self.msg", "self.no_logs", "self.formatter", "self.logger", "self.old_handlers", "self.old_level", "self.old_propagate"]
/-! ### The handler -/
def HandlerInitL (p : Unit → M V) : Prop := Obeys HandlerInitAt p
theorem handlerInit_law : HandlerInitL fun _ => handlerInit := obeys fun _ _ _ _ => handlerInit_iff
theorem handlerInit_wrong {p : Unit → M V} (w) (d : look lgNs (p () w ab) ≠ look lgNs (handlerInit w ab)) : ¬HandlerInitL p := not_obeys (At := HandlerInitAt) (f := fun _ => handlerInit) (fun _ _ _ _ => handlerInit_iff) lgNs () w ab d
/-- The class above is not called. -/
theorem handlerInit_wrong1 : ¬HandlerInitL (fun _ => do puts [(cs "self.watcher.records", ← newM 0 .nil), (cs "self.watcher.output", ← newM 1 .nil)]; return .none) := handlerInit_wrong w0 (by decide +kernel)
/-- One list for both -/
theorem handlerInit_wrong2 : ¬HandlerInitL (fun _ => do let _ ← call "logging.Handler.__init__" [me]; let l ← newM 0 .nil; puts [(cs "self.watcher.records", l), (cs "self.watcher.output", l)]; return .none) := handlerInit_wrong w0 (by decide +kernel)
/-- One pair of lists for all handlers -/
theorem handlerInit_wrong3 : ¬HandlerInitL (fun _ => clAfter handlerInit [("self.watcher.records", listV []), ("self.watcher.output", listV [])]) := handlerInit_wrong w0 (by decide +kernel)
/-- flush() -/
theorem flush_law : GivesL .none nothing0 := nothing_law
def EmitL (p : T × V → M V) : Prop := Obeys (fun a => EmitAt a.1 a.2) p
theorem emit_law : EmitL fun a => emit a.1 a.2 := obeys fun _ _ _ _ => emit_iff
def twoLists : S := have_ [("self.watcher.records", listV []), ("self.watcher.output", listV [])]
theorem emit_wrong {p} (w s) (d : look lgNs (p (C1, .obj 1) w s) ≠ look lgNs (emit C1 (.obj 1) w s)) : ¬EmitL p := not_obeys (f := fun a : T × V => emit a.1 a.2) (fun _ _ _ _ => emit_iff) lgNs _ w s d
/-- A record that cannot be formatted is not kept. -/
theorem emit_wrong1 : ¬EmitL (fun a => do let m ← call "self.format" [a.2]; appendTo "self.watcher.records" (noField a.1 "watcher") a.2; appendTo "self.watcher.output" (noField a.1 "watcher") m; return .none) := emit_wrong (tell [VE]) twoLists (by decide +kernel)
/-- The text goes to the records. -/
theorem emit_wrong2 : ¬EmitL (fun a => do appendTo "self.watcher.output" (noField a.1 "watcher") a.2; let m ← call "self.format" [a.2]; appendTo "self.watcher.records" (noField a.1 "watcher") m; return .none) := emit_wrong (tell [.ok (st "m")]) twoLists (by decide +kernel)
/-- As a handler of logging does it: an exception of format is taken. -/
theorem emit_wrong3 : ¬EmitL (fun a => quiet (emit a.1 a.2)) := emit_wrong (tell [VE]) twoLists (by decide +kernel)
/-- The last record only -/
theorem emit_wrong4 : ¬EmitL (fun a => do setIn "self.watcher.records" (V.list [a.2]); let m ← call "self.format" [a.2]; appendTo "self.watcher.output" (noField a.1 "watcher") m; return .none) := emit_wrong w0 (have_ [("self.watcher.records", listV [.obj 5]), ("self.watcher.output", listV [])]) (by decide +kernel)

/-! ### The context -/
abbrev LogsArgs := (V × V × V × V) × Option V
def LogsInitL (p : LogsArgs → M V) : Prop := Obeys (fun a w s y => ∀ f, Arg a.2 .none f → LogsInitAt a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 f w s y) p
theorem logsInitA_iff (a : LogsArgs) (w s y) : (∀ f, Arg a.2 .none f → LogsInitAt a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 f w s y) ↔ y = logsInitA a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2 w s := given (f := fun v => logsInit a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 v w s) fun _ => logsInit_iff
theorem logsInit_law : LogsInitL fun a => logsInitA a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2 := obeys logsInitA_iff
theorem logsInit_wrong {p} (level f w) (d : look lgNs (p ((.obj 1, .obj 2, level, .bool true), f) w ab) ≠ look lgNs (logsInitA (.obj 1) (.obj 2) level (.bool true) f w ab)) : ¬LogsInitL p := not_obeys (f := fun a : LogsArgs => logsInitA a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) logsInitA_iff lgNs _ w ab d
/-- Without a level: WARNING -/
theorem logsInit_wrong1 : ¬LogsInitL (fun a => do let r ← logsInitA a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2; if a.1.2.2.1 = .none then do set "self.level" (.int 30); return r else return r) := logsInit_wrong .none none w0 (by decide +kernel)
/-- The level as it was given -/
theorem logsInit_wrong2 : ¬LogsInitL (fun a => do let r ← logsInitA a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2; if a.1.2.2.1 ≠ .none then do set "self.level" a.1.2.2.1; return r else return r) := logsInit_wrong (st "INFO") none (tell [.ok (.int 20)]) (by decide +kernel)
/-- A name that is not known gives None. -/
theorem logsInit_wrong3 : ¬LogsInitL (fun a => altered (renamed "logging._nameToLevel.get" fun c => { c with args := c.args.take 1 }) (logsInitA a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2)) := logsInit_wrong (st "X") none w0 (by decide +kernel)
/-- `if level is not None` -/
theorem logsInit_wrong4 : ¬LogsInitL (fun a => do let r ← logsInitA a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2; if a.1.2.2.1 = .int 0 then do set "self.level" (.int 0); return r else return r) := logsInit_wrong (.int 0) none w0 (by decide +kernel)
/-- The formatter is dropped. -/
theorem logsInit_wrong5 : ¬LogsInitL (fun a => logsInitA a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 none) := logsInit_wrong .none (some (.obj 5)) w0 (by decide +kernel)
def LogsEnterL (p : T → M V) : Prop := Obeys LogsEnterAt p
theorem logsEnter_law : LogsEnterL logsEnter := obeys fun _ _ _ _ => logsEnter_iff
def lgS (noLogs : Bool) (formatter : V := .none) : S := have_ [("self.logger_name", st "n"), ("self.level", .int 20), ("self.formatter", formatter), ("self.no_logs", .bool noLogs), ("self.logger", .obj 3), ("self.old_handlers", .obj 6), ("self.old_level", .int 30), ("self.old_propagate", .bool true), ("self.watcher", .obj 8)]
theorem logsEnter_wrong {p} (w s) (d : look lgNs (p C1 w s) ≠ look lgNs (logsEnter C1 w s)) : ¬LogsEnterL p := not_obeys (At := LogsEnterAt) (fun _ _ _ _ => logsEnter_iff) lgNs C1 w s d
def lgW : World := by_ [("isinstance", no), ("logging.getLogger", o 3), ("logging.Formatter", o 4), ("_CapturingHandler", o 5), ("getattr", o 7), ("()", ok), ("setattr", ok), ("[:]", o 9), ("bool", yes)]
/-- The watcher comes in both cases. -/
theorem logsEnter_wrong1 : ¬LogsEnterL (fun c => do let _ ← logsEnter c; sf c "watcher") := logsEnter_wrong lgW (lgS true) (by decide +kernel)
/-- The logger still tells its parents. -/
theorem logsEnter_wrong2 : ¬LogsEnterL (fun c => altered (renamed "setattr" fun x => if x.args.contains (st "propagate") then { x with args := x.args.take 2 ++ [.bool true] } else x) (logsEnter c)) := logsEnter_wrong lgW (lgS false) (by decide +kernel)
/-- Another format -/
theorem logsEnter_wrong3 : ¬LogsEnterL (fun c => altered (renamed "logging.Formatter" fun x => { x with args := [st "%(message)s"] }) (logsEnter c)) := logsEnter_wrong lgW (lgS false) (by decide +kernel)
/-- The formatter that was given is not used. -/
theorem logsEnter_wrong4 : ¬LogsEnterL (fun c => do let f ← sf c "formatter"; set "self.formatter" .none; let r ← logsEnter c; set "self.formatter" f; return r) := logsEnter_wrong lgW (lgS false (.obj 11)) (by decide +kernel)
/-- The handlers of the logger as they are, not a copy -/
theorem logsEnter_wrong5 : ¬LogsEnterL (fun c => do let r ← logsEnter c; set "self.old_handlers" (listV [.int 1]); return r) := logsEnter_wrong (by_ [("isinstance", no), ("logging.getLogger", o 3), ("logging.Formatter", o 4), ("_CapturingHandler", o 5), ("getattr", .ok (listV [.int 1]))]) (lgS false) (by decide +kernel)
def LogsExitL (p : T × V × V × V → M V) : Prop := Obeys (fun a => LogsExitAt a.1 a.2.1) p
theorem logsExit_law : LogsExitL fun a => logsExit a.1 a.2.1 := obeys fun _ _ _ _ => logsExit_iff
theorem logsExit_wrong {p} (e w s) (d : look lgNs (p (C1, e, .none, .none) w s) ≠ look lgNs (logsExit C1 e w s)) : ¬LogsExitL p := not_obeys (f := fun a : T × V × V × V => logsExit a.1 a.2.1) (fun _ _ _ _ => logsExit_iff) lgNs _ w s d
def lxW (n : Nat) : World := by_ [("getattr", o 7), ("()", ok), ("setattr", ok), ("len", .ok (.int n)), ("repr", .ok (st "r")), ("format", .ok (st "f")), ("logging.getLevelName", .ok (st "INFO"))]
/-- An exception ends it before the logger is as it was. -/
theorem logsExit_wrong1 : ¬LogsExitL (fun a => if a.2.1 ≠ .none then return .bool false else logsExit a.1 a.2.1) := logsExit_wrong (.obj 1) (lxW 0) (lgS false) (by decide +kernel)
/-- The exception of the block is taken. -/
theorem logsExit_wrong2 : ¬LogsExitL (fun a => do let r ← logsExit a.1 a.2.1; if r = .bool false then return .bool true else return r) := logsExit_wrong (.obj 1) (lxW 0) (lgS false) (by decide +kernel)
/-- assertNoLogs fails without logs. -/
theorem logsExit_wrong3 : ¬LogsExitL (fun a => do let n ← sf a.1 "no_logs"; set "self.no_logs" (.bool (!n.tru)); let r ← logsExit a.1 a.2.1; set "self.no_logs" n; return r) := logsExit_wrong .none (lxW 0) (lgS true) (by decide +kernel)
/-- The number of the level in place of its name -/
theorem logsExit_wrong4 : ¬LogsExitL (fun a => altered (renamed "self._raiseFailure" fun c => { c with args := [st "no logs of level 20 or higher triggered on f"] }) (logsExit a.1 a.2.1)) := logsExit_wrong .none (lxW 0) (lgS false) (by decide +kernel)
/-- The level stays that of the context. -/
theorem logsExit_wrong5 : ¬LogsExitL (fun a => do let o ← sf a.1 "old_level"; let l ← sf a.1 "level"; set "self.old_level" l; let r ← logsExit a.1 a.2.1; set "self.old_level" o; return r) := logsExit_wrong .none (lxW 1) (lgS false) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
