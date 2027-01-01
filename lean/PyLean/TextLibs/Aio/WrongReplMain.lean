import PyLean.TextLibs.Aio.ReplMain
import PyLean.TextLibs.Aio.WrongSslState

/-! Lib/asyncio/__main__.py: wrong functions that the laws of Aio/ReplMain.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The global variables that are looked at -/
def rmN : List String := ["main.return_code", "main.repl_future", "main.keyboard_interrupted"]
/-- The module has the console 50 and the loop 51; p: _pyrepl is used; k: Ctrl+C was pressed. -/
def rmS (p : Bool := false) (k : Bool := false) : S := have_ [("main.CAN_USE_PYREPL", .bool p), ("main.console", .obj 50), ("main.loop", .obj 51), ("main.return_code", .int 0), ("main.keyboard_interrupted", .bool k), ("main.repl_future", .obj 9)]
def rmW (ms : List (String × List A) := []) (x : List (String × A) := []) : World := slW (x ++ [("flags", o 52), ("quiet", no), ("ignore_environment", no), ("version", .ok (st "3.15.2")), ("platform", .ok (st "linux")), ("ps1", oops "AttributeError"), ("prompt", .ok (st "<p>")), ("reset", .ok (st "<r>")), ("keyword", .ok (st "<k>"))])
  (ms ++ [("bool", [no]), ("os.getenv", [nn]), ("get_theme", [o 69]), ("concurrent.futures.Future", [o 60]), ("result", [o 61]), ("contextvars.copy_context", [o 62]), ("exc.code", [.ok (.int 3)]), ("compile", [o 63]), ("import", [o 64]), ("tokenize.open", [o 65]), ("with", [o 66]), ("read", [.ok (st "x = 1")]), ("create_task", [o 67]), ("inspect.iscoroutine", [no]), ("types.FunctionType", [o 68])])
/-- The function that types.FunctionType() gives is the object 68; what it gives is r. -/
def rmF (r : A := o 70) (ms : List (String × List A) := []) : World := let w := rmW ms; { w with run := fun c s => if c.fn = cs "()" ∧ c.args.head? = some (.obj 68) then (r, s.attrs) else w.run c s }
def rmX (c : String) (l : List String := []) : A := oops c l
/-- What import gives is called by _pyrepl: r is the answer. -/
def rmP (r : A) : World := let w := rmW; { w with run := fun c s => if c.fn = cs "()" ∧ c.args.head? = some (.obj 64) then (r, s.attrs) else w.run c s }
/-- After p the global variable n is v. -/
def leftG (n : String) (v : V) (p : L V) : L V := do let r ← p; let _ ← lift (putVars [(cs ("main." ++ n), v)]); return r
/-- Without a name of the file -/
theorem rmInit_wrong1 : ¬Law RmInit (fun a => nk "super().__init__" (rmInit a)) := no_lawG rmInit_iff rmN 60 (me1, V.obj 2, V.obj 3) (rmW [] [("flags", .ok (.int 512))]) rmS (by decide +kernel)
/-- The other flags are lost. -/
theorem rmInit_wrong2 : ¬Law RmInit (fun a => setTo "flags" (.int 8192) (rmInit a)) := no_lawG rmInit_iff rmN 60 (me1, V.obj 2, V.obj 3) (rmW [] [("flags", .ok (.int 512))]) rmS (by decide +kernel)
/-- No await at the top level -/
theorem rmInit_wrong3 : ¬Law RmInit (fun a => ns "flags" (rmInit a)) := no_lawG rmInit_iff rmN 60 (me1, V.obj 2, V.obj 3) (rmW [] [("flags", .ok (.int 512))]) rmS (by decide +kernel)
/-- 8192 is added a second time. -/
theorem rmInit_wrong4 : ¬Law RmInit (fun a => setTo "flags" (.int 16896) (rmInit a)) := no_lawG rmInit_iff rmN 60 (me1, V.obj 2, V.obj 3) (rmW [] [("flags", .ok (.int 8704))]) rmS (by decide +kernel)
theorem rmInit_wrong5 : ¬Law RmInit (fun a => ns "context" (rmInit a)) := no_lawG rmInit_iff rmN 60 (me1, V.obj 2, V.obj 3) (rmW [] [("flags", .ok (.int 512))]) rmS (by decide +kernel)
theorem rmInit_wrong6 : ¬Law RmInit (fun a => setTo "loop" .none (rmInit a)) := no_lawG rmInit_iff rmN 60 (me1, V.obj 2, V.obj 3) (rmW [] [("flags", .ok (.int 512))]) rmS (by decide +kernel)
/-- The names of the console are not given. -/
theorem rmCallback_wrong1 : ¬Law RmCallback (fun a => argF "types.FunctionType" (fun l => l.take 1) (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ rmF rmS (by decide +kernel)
/-- The thread waits for ever. -/
theorem rmCallback_wrong2 : ¬Law RmCallback (fun a => sk "set_result" (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ rmF rmS (by decide +kernel)
/-- The value is lost. -/
theorem rmCallback_wrong3 : ¬Law RmCallback (fun a => argM "set_result" (fun _ => [.none]) (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ rmF rmS (by decide +kernel)
/-- The future of the last line is kept. -/
theorem rmCallback_wrong4 : ¬Law RmCallback (fun a => leftG "repl_future" (.obj 9) (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ rmF rmS (by decide +kernel)
/-- What is no coroutine becomes a task. -/
theorem rmCallback_wrong5 : ¬Law RmCallback (fun a => hear "inspect.iscoroutine" yes (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ rmF rmS (by decide +kernel)
/-- A coroutine is not run. -/
theorem rmCallback_wrong6 : ¬Law RmCallback (fun a => hear "inspect.iscoroutine" no (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ (rmF (o 70) [("inspect.iscoroutine", [yes])]) rmS (by decide +kernel)
/-- The task runs in another context. -/
theorem rmCallback_wrong7 : ¬Law RmCallback (fun a => nk "create_task" (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ (rmF (o 70) [("inspect.iscoroutine", [yes])]) rmS (by decide +kernel)
theorem rmCallback_wrong8 : ¬Law RmCallback (fun a => sk "futures._chain_future" (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ (rmF (o 70) [("inspect.iscoroutine", [yes])]) rmS (by decide +kernel)
theorem rmCallback_wrong9 : ¬Law RmCallback (fun a => argF "futures._chain_future" List.reverse (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ (rmF (o 70) [("inspect.iscoroutine", [yes])]) rmS (by decide +kernel)
/-- Ctrl+C does not find the task. -/
theorem rmCallback_wrong10 : ¬Law RmCallback (fun a => leftG "repl_future" .none (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ (rmF (o 70) [("inspect.iscoroutine", [yes])]) rmS (by decide +kernel)
/-- A failure of create_task() is lost. -/
theorem rmCallback_wrong11 : ¬Law RmCallback (fun a => sk "set_exception" (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ (rmF (o 70) [("inspect.iscoroutine", [yes]), ("create_task", [rmX "RuntimeError"])]) rmS (by decide +kernel)
theorem rmCallback_wrong12 : ¬Law RmCallback (fun a => leftG "keyboard_interrupted" (.bool false) (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ (rmF (rmX "KeyboardInterrupt")) rmS (by decide +kernel)
/-- Each exception counts as Ctrl+C. -/
theorem rmCallback_wrong13 : ¬Law RmCallback (fun a => leftG "keyboard_interrupted" (.bool true) (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ (rmF (rmX "ValueError")) rmS (by decide +kernel)
/-- exit(3) in a line gives the code 0. -/
theorem rmCallback_wrong14 : ¬Law RmCallback (fun a => leftG "return_code" (.int 0) (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ (rmF (rmX "SystemExit")) rmS (by decide +kernel)
theorem rmCallback_wrong15 : ¬Law RmCallback (fun a => sk "stop" (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ (rmF (rmX "SystemExit")) rmS (by decide +kernel)
theorem rmCallback_wrong16 : ¬Law RmCallback (fun a => sk "set_exception" (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ (rmF (rmX "ValueError")) rmS (by decide +kernel)
/-- That Ctrl+C was pressed is not forgotten. -/
theorem rmCallback_wrong17 : ¬Law RmCallback (fun a => leftG "keyboard_interrupted" (.bool true) (rmCallback a)) := no_lawG rmCallback_iff rmN 60 ⟨me1, V.obj 2, V.obj 60⟩ rmF (rmS false true) (by decide +kernel)
/-- The line runs in another context. -/
theorem rmRun_wrong1 : ¬Law RmRun (fun a => nk "call_soon_threadsafe" (rmRun a)) := no_lawG rmRun_iff rmN 60 (me1, V.obj 2) rmW rmS (by decide +kernel)
/-- The line is never run. -/
theorem rmRun_wrong2 : ¬Law RmRun (fun a => sk "call_soon_threadsafe" (rmRun a)) := no_lawG rmRun_iff rmN 60 (me1, V.obj 2) rmW rmS (by decide +kernel)
/-- The value is dropped. -/
theorem rmRun_wrong3 : ¬Law RmRun (fun a => andV .none (rmRun a)) := no_lawG rmRun_iff rmN 60 (me1, V.obj 2) rmW rmS (by decide +kernel)
/-- Another code -/
theorem rmRun_wrong4 : ¬Law RmRun (fun a => argM "call_soon_threadsafe" (fun _ => [callbackV me1 (.obj 3) (.obj 60)]) (rmRun a)) := no_lawG rmRun_iff rmN 60 (me1, V.obj 2) rmW rmS (by decide +kernel)
theorem rmRun_wrong5 : ¬Law RmRun (fun a => leftG "return_code" (.int 0) (rmRun a)) := no_lawG rmRun_iff rmN 60 (me1, V.obj 2) (rmW [("result", [rmX "SystemExit"])]) rmS (by decide +kernel)
theorem rmRun_wrong6 : ¬Law RmRun (fun a => sk "stop" (rmRun a)) := no_lawG rmRun_iff rmN 60 (me1, V.obj 2) (rmW [("result", [rmX "SystemExit"])]) rmS (by decide +kernel)
theorem rmRun_wrong7 : ¬Law RmRun (fun a => sk "showtraceback" (rmRun a)) := no_lawG rmRun_iff rmN 60 (me1, V.obj 2) (rmW [("result", [rmX "ValueError"])]) rmS (by decide +kernel)
/-- STATEMENT_FAILED is not given. -/
theorem rmRun_wrong8 : ¬Law RmRun (fun a => andV .none (rmRun a)) := no_lawG rmRun_iff rmN 60 (me1, V.obj 2) (rmW [("result", [rmX "ValueError"])]) rmS (by decide +kernel)
/-- Ctrl+C is not told. -/
theorem rmRun_wrong9 : ¬Law RmRun (fun a => sk "write" (rmRun a)) := no_lawG rmRun_iff rmN 60 (me1, V.obj 2) (rmW [("result", [rmX "KeyboardInterrupt"])]) (rmS false true) (by decide +kernel)
/-- Without the line feed before it -/
theorem rmRun_wrong10 : ¬Law RmRun (fun a => argM "write" (fun _ => [st "KeyboardInterrupt\n"]) (rmRun a)) := no_lawG rmRun_iff rmN 60 (me1, V.obj 2) (rmW [("result", [rmX "KeyboardInterrupt"])]) (rmS false true) (by decide +kernel)
/-- It is told when _pyrepl is used too. -/
theorem rmRun_wrong11 : ¬Law RmRun (fun a => do let r ← (rmRun a); let _ ← me a.1 "write" [st "\nKeyboardInterrupt\n"]; return r) := no_lawG rmRun_iff rmN 60 (me1, V.obj 2) (rmW [("result", [rmX "KeyboardInterrupt"])]) (rmS true true) (by decide +kernel)
theorem rmRun_wrong12 : ¬Law RmRun (fun a => passL "CancelledError" (rmRun a)) := no_lawG rmRun_iff rmN 60 (me1, V.obj 2) (rmW [("result", [rmX "ValueError"]), ("showtraceback", [rmX "CancelledError"])]) rmS (by decide +kernel)
/-- Without the first lines -/
theorem rmThread_wrong1 : ¬Law RmThread (fun a => argM "write" (fun _ => [st ">>> import asyncio\n"]) (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 rmW rmS (by decide +kernel)
/-- The prompt of sys is not looked at. -/
theorem rmThread_wrong2 : ¬Law RmThread (fun a => argM "write" (fun _ => [st ">>> import asyncio\n"]) (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 (rmW [] [("ps1", .ok (st "$ ")), ("nothing", oops "AttributeError")]) rmS (by decide +kernel)
/-- interact() writes lines of its own. -/
theorem rmThread_wrong3 : ¬Law RmThread (fun a => nk "interact" (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 rmW rmS (by decide +kernel)
theorem rmThread_wrong4 : ¬Law RmThread (fun a => nk "warnings.filterwarnings" (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 rmW rmS (by decide +kernel)
theorem rmThread_wrong5 : ¬Law RmThread (fun a => argF "warnings.filterwarnings" (fun _ => [st "error"]) (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 rmW rmS (by decide +kernel)
theorem rmThread_wrong6 : ¬Law RmThread (fun a => sk "warnings.filterwarnings" (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 rmW rmS (by decide +kernel)
/-- The loop never ends. -/
theorem rmThread_wrong7 : ¬Law RmThread (fun a => sk "call_soon_threadsafe" (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 rmW rmS (by decide +kernel)
/-- It does not end after an exception. -/
theorem rmThread_wrong8 : ¬Law RmThread (fun a => sk "call_soon_threadsafe" (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 (rmW [("interact", [rmX "SystemExit"])]) rmS (by decide +kernel)
theorem rmThread_wrong9 : ¬Law RmThread (fun a => passL "SystemExit" (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 (rmW [("interact", [rmX "SystemExit"])]) rmS (by decide +kernel)
theorem rmThread_wrong10 : ¬Law RmThread (fun a => sk "sys.audit" (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 (rmW [("os.getenv", [.ok (st "f.py")])]) rmS (by decide +kernel)
/-- The file stays open. -/
theorem rmThread_wrong11 : ¬Law RmThread (fun a => sk "with end" (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 (rmW [("os.getenv", [.ok (st "f.py")])]) rmS (by decide +kernel)
theorem rmThread_wrong12 : ¬Law RmThread (fun a => sk "exec" (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 (rmW [("os.getenv", [.ok (st "f.py")])]) rmS (by decide +kernel)
/-- The name of the file is lost. -/
theorem rmThread_wrong13 : ¬Law RmThread (fun a => argF "compile" (fun l => l.take 1 ++ [st "<string>", st "exec"]) (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 (rmW [("os.getenv", [.ok (st "f.py")])]) rmS (by decide +kernel)
theorem rmThread_wrong14 : ¬Law RmThread (fun a => sk "showtraceback" (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 (rmW [("os.getenv", [.ok (st "f.py")]), ("exec", [rmX "ValueError"])]) rmS (by decide +kernel)
/-- exit() in the file is not obeyed. -/
theorem rmThread_wrong15 : ¬Law RmThread (fun a => passL "SystemExit" (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 (rmW [("os.getenv", [.ok (st "f.py")]), ("exec", [rmX "SystemExit"])]) rmS (by decide +kernel)
/-- The coloured prompt is not used. -/
theorem rmThread_wrong16 : ¬Law RmThread (fun a => ns "ps1" (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 rmW (rmS true) (by decide +kernel)
theorem rmThread_wrong17 : ¬Law RmThread (fun a => setTo "ps1" (st ">>> ") (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 rmW (rmS true) (by decide +kernel)
theorem rmThread_wrong18 : ¬Law RmThread (fun a => (argF "()" (fun l => if l = [.obj 64, .obj 50] then [.obj 64] else l) (rmThread a))) := no_lawG rmThread_iff rmN 60 me1 rmW (rmS true) (by decide +kernel)
theorem rmThread_wrong19 : ¬Law RmThread (fun a => leftG "return_code" (.int 1) (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 rmW (rmS true) (by decide +kernel)
/-- An error of the console counts as success. -/
theorem rmThread_wrong20 : ¬Law RmThread (fun a => leftG "return_code" (.int 0) (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 (rmP (rmX "ValueError")) (rmS true) (by decide +kernel)
theorem rmThread_wrong21 : ¬Law RmThread (fun a => argM "write" (fun l => if l = [st "Internal error, "] then [] else l) (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 (rmP (rmX "ValueError")) (rmS true) (by decide +kernel)
/-- exit() counts as an error. -/
theorem rmThread_wrong22 : ¬Law RmThread (fun a => leftG "return_code" (.int 1) (rmThread a)) := no_lawG rmThread_iff rmN 60 me1 (rmP (rmX "SystemExit")) (rmS true) (by decide +kernel)
theorem rmBreak_wrong1 : ¬Law RmBreak (fun a => argM "add" (fun _ => []) (rmBreak a)) := no_lawG rmBreak_iff rmN 60 me1 (rmW [("", [o 71])] [("threading_hook", o 72)]) (rmS true) (by decide +kernel)
theorem rmBreak_wrong2 : ¬Law RmBreak (fun a => sk "add" (rmBreak a)) := no_lawG rmBreak_iff rmN 60 me1 (rmW [("", [o 71])] [("threading_hook", o 72)]) (rmS true) (by decide +kernel)
theorem rmBreak_wrong3 : ¬Law RmBreak (fun a => return .none) := no_lawG rmBreak_iff rmN 60 me1 (rmW [("", [o 71])] [("threading_hook", o 72)]) (rmS true) (by decide +kernel)
/-- A hook that is None is called. -/
theorem rmBreak_wrong4 : ¬Law RmBreak (fun a => do let g ← fn "import" [st "_pyrepl.simple_interact",V.list [st "_get_reader"]]; let r ← app g []; let h ← rd r "threading_hook"; let _ ← me h "add" [st ""]; return .none) := no_lawG rmBreak_iff rmN 60 me1 (rmW [("", [o 71])] [("threading_hook", nn)]) (rmS true) (by decide +kernel)
/-- _pyrepl is asked although it is not used. -/
theorem rmBreak_wrong5 : ¬Law RmBreak (fun a => do let g ← fn "import" [st "_pyrepl.simple_interact",V.list [st "_get_reader"]]; let r ← app g []; let h ← rd r "threading_hook"; if h = .none then return .none else do let h ← rd r "threading_hook"; let _ ← me h "add" [st ""]; return .none) := no_lawG rmBreak_iff rmN 60 me1 (rmW [("", [o 71])] [("threading_hook", o 72)]) (rmS false) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
