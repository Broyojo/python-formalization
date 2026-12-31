import PyLean.TextLibs.Aio.BeTasks
import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/base_events.py: wrong functions that the laws of Aio/BeTasks.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### Futures and tasks -/
def zbTkW (f : A := nn) (t : A := nn) (e : A := ok) : World := mW [("_check_closed", [e]), ("_task_factory", [o 6])] [("_task_factory", f), ("_source_traceback", t)] [("tasks.Task", [o 5]), ("futures.Future", [o 5]), ("callable", [no]), ("bool", [yes]), ("repr", [.ok (st "<x>")])]
/-- The future belongs to the loop of the thread. -/
theorem beFuture_wrong1 : ¬Law BeFuture (fun a => nk "futures.Future" (beFuture a)) := refutedBy beFuture_iff me1 zbTkW
theorem beFuture_wrong2 : ¬Law BeFuture (fun a => andV .none (beFuture a)) := refutedBy beFuture_iff me1 zbTkW
theorem beFuture_wrong3 : ¬Law BeFuture (fun a => fn "asyncio.Future" [] [(cs "loop", a)]) := refutedBy beFuture_iff me1 zbTkW
def zbTkA : TaskBy := ⟨me1, .obj 2, [(cs "name", .obj 3)]⟩
theorem beTask_wrong1 : ¬Law BeTask (fun a => sk "_check_closed" (beTask a)) := refutedBy beTask_iff zbTkA zbTkW
/-- The name and the context are lost. -/
theorem beTask_wrong2 : ¬Law BeTask (fun a => beTask { a with kw := [] }) := refutedBy beTask_iff zbTkA zbTkW
/-- A second loop is passed over. -/
theorem beTask_wrong3 : ¬Law BeTask (fun a => beTask { a with kw := a.kw.filter fun x => x.1 ≠ cs "loop" }) := refutedBy beTask_iff ⟨me1, .obj 2, [(cs "loop", .obj 3)]⟩ zbTkW
theorem beTask_wrong4 : ¬Law BeTask (fun a => sk "del []" (beTask a)) := refutedBy beTask_iff zbTkA (zbTkW nn (o 9))
/-- The factory is not asked. -/
theorem beTask_wrong5 : ¬Law BeTask (fun a => seeA "_task_factory" nn (beTask a)) := refutedBy beTask_iff zbTkA (zbTkW (o 6))
theorem beTask_wrong6 : ¬Law BeTask (fun a => passL "OSError" (beTask a)) := refutedBy beTask_iff zbTkA (zbTkW nn nn ose)
theorem beTask_wrong7 : ¬Law BeTask (fun a => argF "tasks.Task" (fun _ => []) (beTask a)) := refutedBy beTask_iff zbTkA zbTkW
/-- What cannot be called is taken. -/
theorem beSetFactory_wrong1 : ¬Law BeSetFactory (fun a => hear "callable" yes (beSetFactory a)) := refutedBy beSetFactory_iff (me1, .obj 2) zbTkW
theorem beSetFactory_wrong2 : ¬Law BeSetFactory (fun a => passL "TypeError" (beSetFactory a)) := refutedBy beSetFactory_iff (me1, .obj 2) zbTkW
theorem beSetFactory_wrong3 : ¬Law BeSetFactory (fun a => beSetFactory (a.1, if a.2 = .none then .obj 5 else a.2)) := refutedBy beSetFactory_iff (me1, .none) zbTkW
theorem beSetFactory_wrong4 : ¬Law BeSetFactory (fun a => ns "_task_factory" (beSetFactory a)) := refutedBy beSetFactory_iff (me1, .none) zbTkW
theorem beSetHandler_wrong1 : ¬Law BeSetHandler (fun a => hear "callable" yes (beSetHandler a)) := refutedBy beSetHandler_iff (me1, .obj 2) zbTkW
theorem beSetHandler_wrong2 : ¬Law BeSetHandler (fun a => passL "TypeError" (beSetHandler a)) := refutedBy beSetHandler_iff (me1, .obj 2) zbTkW
theorem beSetHandler_wrong3 : ¬Law BeSetHandler (fun a => ns "_exception_handler" (beSetHandler a)) := refutedBy beSetHandler_iff (me1, .none) zbTkW
theorem beSetHandler_wrong4 : ¬Law BeSetHandler (fun a => do if a.2 = .none then fail (typeX (cs "A callable object or None is expected, got None")) else (beSetHandler a)) := refutedBy beSetHandler_iff (me1, .none) zbTkW

/-! ### Asynchronous generators -/
def zbAgW (c : A := no) (b : A := yes) : World := mW [("discard", [ok]), ("add", [ok]), ("is_closed", [c]), ("aclose", [o 4]), ("call_soon_threadsafe", [ok])] [("_asyncgens", o 3), ("_asyncgens_shutdown_called", b), ("create_task", o 5)] [("repr", [.ok (st "<g>")])]
theorem beFinal_wrong1 : ¬Law BeFinal (fun a => sk "discard" (beFinal a)) := refutedBy beFinal_iff (me1, .obj 2) zbAgW
/-- A coroutine is made for a loop that is closed. -/
theorem beFinal_wrong2 : ¬Law BeFinal (fun a => hear "is_closed" no (beFinal a)) := refutedBy beFinal_iff (me1, .obj 2) (zbAgW yes)
theorem beFinal_wrong3 : ¬Law BeFinal (fun a => sk "call_soon_threadsafe" (beFinal a)) := refutedBy beFinal_iff (me1, .obj 2) zbAgW
/-- A finalizer can run in another thread. -/
theorem beFinal_wrong4 : ¬Law BeFinal (fun a => asA "call_soon_threadsafe" "call_soon" (beFinal a)) := refutedBy beFinal_iff (me1, .obj 2) zbAgW
theorem beFirst_wrong1 : ¬Law BeFirst (fun a => sk "warnings.warn" (beFirst a)) := refutedBy beFirst_iff (me1, .obj 2) zbAgW
theorem beFirst_wrong2 : ¬Law BeFirst (fun a => sk "add" (beFirst a)) := refutedBy beFirst_iff (me1, .obj 2) zbAgW
theorem beFirst_wrong3 : ¬Law BeFirst (fun a => seeA "_asyncgens_shutdown_called" yes (beFirst a)) := refutedBy beFirst_iff (me1, .obj 2) (zbAgW no no)
theorem beFirst_wrong4 : ¬Law BeFirst (fun a => nk "warnings.warn" (beFirst a)) := refutedBy beFirst_iff (me1, .obj 2) zbAgW
def zbGensW (r : List V) (n : A := int 2) (aw : A := .ok (V.list r)) : World := mW [("clear", [ok]), ("aclose", [o 7, o 8]), ("call_exception_handler", [ok])] [("_asyncgens", o 3)] [("len", [n]), ("iter", [o 4]), ("next", [o 5, o 6, err "StopIteration"]), ("tasks.gather", [o 9]), ("await", [aw]), ("isinstance", [yes, no]), ("repr", [.ok (st "<g>")])]
theorem beGens_wrong1 : ¬Law BeGens (fun a => sk "clear" (beGens a)) := refutedBy beGens_iff me1 (zbGensW [.obj 10, .obj 11])
/-- An error of a generator is told to nobody. -/
theorem beGens_wrong2 : ¬Law BeGens (fun a => sk "call_exception_handler" (beGens a)) := refutedBy beGens_iff me1 (zbGensW [.obj 10, .obj 11])
/-- A generator without an error is told too. -/
theorem beGens_wrong3 : ¬Law BeGens (fun a => hear "isinstance" yes (beGens a)) := refutedBy beGens_iff me1 (zbGensW [.obj 10, .obj 11])
/-- The first error ends the wait for the others. -/
theorem beGens_wrong4 : ¬Law BeGens (fun a => nk "tasks.gather" (beGens a)) := refutedBy beGens_iff me1 (zbGensW [.obj 10, .obj 11])
theorem beGens_wrong5 : ¬Law BeGens (fun a => ns "_asyncgens_shutdown_called" (beGens a)) := refutedBy beGens_iff me1 (zbGensW [.obj 10, .obj 11])
theorem beGens_wrong6 : ¬Law BeGens (fun a => hear "len" (int 0) (beGens a)) := refutedBy beGens_iff me1 (zbGensW [.obj 10, .obj 11])
theorem beGens_wrong7 : ¬Law BeGens (fun a => passL "OSError" (beGens a)) := refutedBy beGens_iff me1 (zbGensW [] (int 2) ose)

/-! ### Executors -/
def zbBxW (x : A := o 3) (aw : A := ok) (b : A := no) : World := mW [("create_future", [o 4]), ("start", [ok]), ("join", [ok]), ("shutdown", [ok])] [("_default_executor", x), ("_do_shutdown", o 5)] [("threading.Thread", [o 6]), ("timeouts.timeout", [o 7]), ("await", [aw]), ("async with end", [b])]
def zbTmo : A := err "TimeoutError" ["OSError"]
theorem beEndExec_wrong1 : ¬Law BeEndExec (fun a => ns "_executor_shutdown_called" (beEndExec a)) := refutedBy beEndExec_iff (me1, some (.int 5)) zbBxW
/-- The timeout is not used. -/
theorem beEndExec_wrong2 : ¬Law BeEndExec (fun a => beEndExec (a.1, none)) := refutedBy beEndExec_iff (me1, some (.int 5)) zbBxW
/-- Another default -/
theorem beEndExec_wrong3 : ¬Law BeEndExec (fun a => beEndExec (a.1, some (dflt a.2 (.int 60)))) := refutedBy beEndExec_iff (me1, none) zbBxW
theorem beEndExec_wrong4 : ¬Law BeEndExec (fun a => sk "join" (beEndExec a)) := refutedBy beEndExec_iff (me1, some (.int 5)) zbBxW
theorem beEndExec_wrong5 : ¬Law BeEndExec (fun a => sk "start" (beEndExec a)) := refutedBy beEndExec_iff (me1, some (.int 5)) zbBxW
/-- Behind the timeout the executor goes on to take work. -/
theorem beEndExec_wrong6 : ¬Law BeEndExec (fun a => sk "shutdown" (beEndExec a)) := refutedBy beEndExec_iff (me1, some (.int 5)) (zbBxW (o 3) zbTmo)
theorem beEndExec_wrong7 : ¬Law BeEndExec (fun a => argK "shutdown" (fun k => (cs "wait", .bool true) :: k.drop 1) (beEndExec a)) := refutedBy beEndExec_iff (me1, some (.int 5)) (zbBxW (o 3) zbTmo)
theorem beEndExec_wrong8 : ¬Law BeEndExec (fun a => sk "warnings.warn" (beEndExec a)) := refutedBy beEndExec_iff (me1, some (.int 5)) (zbBxW (o 3) zbTmo)
theorem beEndExec_wrong9 : ¬Law BeEndExec (fun a => passL "OSError" (beEndExec a)) := refutedBy beEndExec_iff (me1, some (.int 5)) (zbBxW (o 3) (err "ConnectionError" ["OSError"]))
def zbDsW (c : A := no) (e : A := ok) (k : A := no) : World := mW [("shutdown", [e]), ("is_closed", [c]), ("cancelled", [k]), ("call_soon_threadsafe", [ok])] [("_default_executor", o 3), ("set_exception", o 4)]
/-- The thread does not wait for the executor. -/
theorem beDoShut_wrong1 : ¬Law BeDoShut (fun a => argK "shutdown" (fun _ => [(cs "wait", .bool false)]) (beDoShut a)) := refutedBy beDoShut_iff (me1, .obj 2) zbDsW
theorem beDoShut_wrong2 : ¬Law BeDoShut (fun a => sk "call_soon_threadsafe" (beDoShut a)) := refutedBy beDoShut_iff (me1, .obj 2) zbDsW
theorem beDoShut_wrong3 : ¬Law BeDoShut (fun a => hear "is_closed" no (beDoShut a)) := refutedBy beDoShut_iff (me1, .obj 2) (zbDsW yes)
/-- An error for a future that was cancelled -/
theorem beDoShut_wrong4 : ¬Law BeDoShut (fun a => hear "cancelled" no (beDoShut a)) := refutedBy beDoShut_iff (me1, .obj 2) (zbDsW no ose yes)
/-- The error is lost. -/
theorem beDoShut_wrong5 : ¬Law BeDoShut (fun a => passL "OSError" (do let x ← rd a.1 "_default_executor"; let _ ← me x "shutdown" [] [(cs "wait", .bool true)]; return .none)) := refutedBy beDoShut_iff (me1, .obj 2) (zbDsW no ose)
def zbRiA : ExecBy := ⟨me1, .none, .obj 2, [.obj 3]⟩
def zbBrW (x : A := nn) (e : A := ok) : World := mW [("_check_closed", [ok]), ("_check_callback", [ok]), ("_check_default_executor", [e]), ("submit", [o 6])] [("_default_executor", x), ("_debug", yes)] [("concurrent.futures.ThreadPoolExecutor", [o 5]), ("futures.wrap_future", [o 7]), ("isinstance", [no])]
/-- A new executor for each call -/
theorem beRunIn_wrong1 : ¬Law BeRunIn (fun a => ns "_default_executor" (beRunIn a)) := refutedBy beRunIn_iff zbRiA zbBrW
theorem beRunIn_wrong2 : ¬Law BeRunIn (fun a => sk "_check_default_executor" (beRunIn a)) := refutedBy beRunIn_iff zbRiA zbBrW
theorem beRunIn_wrong3 : ¬Law BeRunIn (fun a => beRunIn { a with args := [] }) := refutedBy beRunIn_iff zbRiA zbBrW
theorem beRunIn_wrong4 : ¬Law BeRunIn (fun a => nk "concurrent.futures.ThreadPoolExecutor" (beRunIn a)) := refutedBy beRunIn_iff zbRiA zbBrW
theorem beRunIn_wrong5 : ¬Law BeRunIn (fun a => nk "futures.wrap_future" (beRunIn a)) := refutedBy beRunIn_iff zbRiA zbBrW
theorem beRunIn_wrong6 : ¬Law BeRunIn (fun a => sk "_check_callback" (beRunIn a)) := refutedBy beRunIn_iff zbRiA zbBrW
/-- The executor of the caller is not used. -/
theorem beRunIn_wrong7 : ¬Law BeRunIn (fun a => beRunIn { a with executor := .none }) := refutedBy beRunIn_iff ({ zbRiA with executor := .obj 9 }) zbBrW
theorem beRunIn_wrong8 : ¬Law BeRunIn (fun a => passL "OSError" (beRunIn a)) := refutedBy beRunIn_iff zbRiA (zbBrW nn ose)
/-- Any object is taken. -/
theorem beSetExec_wrong1 : ¬Law BeSetExec (fun a => hear "isinstance" yes (beSetExec a)) := refutedBy beSetExec_iff (me1, .obj 2) zbBrW
theorem beSetExec_wrong2 : ¬Law BeSetExec (fun a => passL "TypeError" (beSetExec a)) := refutedBy beSetExec_iff (me1, .obj 2) zbBrW
theorem beSetExec_wrong3 : ¬Law BeSetExec (fun a => hear "isinstance" no (beSetExec a)) := refutedBy beSetExec_iff (me1, .obj 2) (slW [] [("isinstance", [yes])])

/-! ### The handling of exceptions -/
def zbDV (l : List V) : V := .dict (V.list l)
def zbCtx1 : V := zbDV [pairV "z" (.int 1), pairV "message" (st "m"), pairV "b" (.int 2)]
def zbCtx2 : V := zbDV [pairV "exception" (.obj 5), pairV "source_traceback" (.obj 6)]
def zbDhW (h : A := nn) : World := mW [] [("_current_handle", h), ("_source_traceback", o 4), ("__traceback__", o 3)] [("type", [o 9]), ("traceback.format_list", [.ok (newV s0 0 (V.list [st "f\n", st "g\n"]))])]
def zbXv : X := builtinX "ValueError" [] (cs "x")
/-- {'context': {'message': 'n', 'exception': e}} -/
def zbNest (e : V) : V := zbDV [pairV "context" (zbDV [pairV "message" (st "n"), pairV "exception" e])]
def zbReW : World := mW [] [("_current_handle", nn)] [("repr", [.ok (st "ValueError('x')")])]
/-- The keys come in the order of the dict. -/
theorem beDefault_wrong1 : ¬Law BeDefault (fun a => do let _ ← fn "logger.error" [st "m\nz: 1\nb: 2"] [(cs "exc_info", .bool false)]; return .none) := refutedBy beDefault_iff (me1, zbCtx1) zbDhW
/-- The message is told a second time. -/
theorem beDefault_wrong2 : ¬Law BeDefault (fun a => do let _ ← fn "logger.error" [st "m\nb: 2\nmessage: 'm'\nz: 1"] [(cs "exc_info", .bool false)]; return .none) := refutedBy beDefault_iff (me1, zbCtx1) zbDhW
theorem beDefault_wrong3 : ¬Law BeDefault (fun a => sk "logger.error" (beDefault a)) := refutedBy beDefault_iff (me1, zbCtx1) zbDhW
theorem beDefault_wrong4 : ¬Law BeDefault (fun a => nk "logger.error" (beDefault a)) := refutedBy beDefault_iff (me1, zbCtx1) zbDhW
/-- The place where the callback was made is not told. -/
theorem beDefault_wrong5 : ¬Law BeDefault (fun a => seeA "_current_handle" nn (beDefault a)) := refutedBy beDefault_iff (me1, zbCtx1) (zbDhW (o 2))
theorem beDefault_wrong6 : ¬Law BeDefault (fun a => beDefault (a.1, zbDV [])) := refutedBy beDefault_iff (me1, zbCtx2) zbDhW
theorem beDefault_wrong7 : ¬Law BeDefault (fun a => do let _ ← fn "logger.error" [st "Unhandled exception"] [(cs "exc_info", .bool false)]; return .none) := refutedBy beDefault_iff (me1, zbDV []) zbDhW
/-- The exception in a context in the context is shown as a tuple. -/
theorem beDefault_wrong8 : ¬Law BeDefault (fun a => beDefault (a.1, zbNest (excObj zbXv))) := refutedBy beDefault_iff (me1, zbNest (excV 1 zbXv)) zbReW
theorem beDefault_wrong9 : ¬Law BeDefault (fun a => do let _ ← fn "logger.error" [st "Unhandled exception in event loop\ncontext: {...}"] [(cs "exc_info", .bool false)]; return .none) := refutedBy beDefault_iff (me1, zbNest (excV 1 zbXv)) zbReW
def zbBtW (h : A := nn) (e : A := ok) (g : A := ok) (x : A := o 8) : World := mW [("default_exception_handler", [e]), ("get_context", [x]), ("run", [g])] [("_exception_handler", h)] [("()", [g])]
def zbCtxT : V := zbDV [pairV "task" (.obj 7), pairV "handle" (.obj 6)]
/-- Ctrl-C is swallowed. -/
theorem beTell_wrong1 : ¬Law BeTell (fun a => passL "KeyboardInterrupt" (beTell a)) := refutedBy beTell_iff (me1, zbCtxT) (zbBtW nn brk)
/-- An error of the default handler goes out. -/
theorem beTell_wrong2 : ¬Law BeTell (fun a => do let _ ← me a.1 "default_exception_handler" [a.2]; return .none) := refutedBy beTell_iff (me1, zbCtxT) (zbBtW nn ose)
/-- The handler of the user does not run in the context of the task. -/
theorem beTell_wrong3 : ¬Law BeTell (fun a => hear "get_context" ok (beTell a)) := refutedBy beTell_iff (me1, zbCtxT) (zbBtW (o 2))
theorem beTell_wrong4 : ¬Law BeTell (fun a => beTell (a.1, zbDV [pairV "handle" (.obj 6)])) := refutedBy beTell_iff (me1, zbCtxT) (zbBtW (o 2))
/-- An error of the handler of the user is told to nobody. -/
theorem beTell_wrong5 : ¬Law BeTell (fun a => sk "default_exception_handler" (beTell a)) := refutedBy beTell_iff (me1, zbCtxT) (zbBtW (o 2) ok ose)
theorem beTell_wrong6 : ¬Law BeTell (fun a => sk "logger.error" (beTell a)) := refutedBy beTell_iff (me1, zbCtxT) (zbBtW (o 2) ose ose)
theorem beTell_wrong7 : ¬Law BeTell (fun a => passL "SystemExit" (beTell a)) := refutedBy beTell_iff (me1, zbCtxT) (zbBtW (o 2) ok (oops "SystemExit"))
theorem beTell_wrong8 : ¬Law BeTell (fun a => seeA "_exception_handler" nn (beTell a)) := refutedBy beTell_iff (me1, zbCtxT) (zbBtW (o 2))

/-! ### The bodies that raise NotImplementedError -/
def zbWsStub : Stub := ⟨"BaseEventLoop._write_to_self", false, ["self"], 1, false, [], false⟩
def zbWsArgs : zbWsStub.Args := ⟨[.obj 1], [], false, by decide⟩
theorem beStub_wrong1 : ¬Law (StubAt zbWsStub) (fun _ => return .none) := refutedBy (stub_iff (f := zbWsStub)) zbWsArgs w0
theorem beStub_wrong2 : ¬Law (StubAt zbWsStub) (fun _ => fail (rtX [])) := refutedBy (stub_iff (f := zbWsStub)) zbWsArgs w0
def zbSpStub : Stub := ⟨"BaseEventLoop._make_subprocess_transport", true, ["self", "protocol", "args", "shell", "stdin", "stdout", "stderr", "bufsize", "extra"], 8, false, [], true⟩
def zbSpArgs : zbSpStub.Args := ⟨[.obj 1, .obj 2, .obj 3, .obj 4, .obj 5, .obj 6, .obj 7, .obj 8], [], false, by decide⟩
/-- The call raises, and not the await. -/
theorem beStub_wrong3 : ¬Law (StubAt zbSpStub) (fun _ => fail notImplX) := refutedBy (stub_iff (f := zbSpStub)) zbSpArgs w0
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
