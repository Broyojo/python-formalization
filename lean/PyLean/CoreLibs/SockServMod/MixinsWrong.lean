import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.SockServMod.Tape0
import PyLean.CoreLibs.SockServMod.MixinsSpec
import PyLean.CoreLibs.SockServMod.MixinsWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.SockServMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `ForkingMixIn.collect_children` that goes over the set itself, which changes on the way -/
theorem collectChildren_wrong1 : Refuted (collectChildren_only sW 9) (collectChildren_w1 sW 9) :=
  bad (collectChildren_only sW 9), ((ob 1), none), { tape := [ok (ob 1), ok (.at 0 []), is 0, ok (.int 1), ok (ob 2), ok (ob 2), ok (ob 5), {}] }
/-- A `ForkingMixIn.collect_children` that waits for each child, also without `blocking` -/
theorem collectChildren_wrong2 : Refuted (collectChildren_only sW 9) (collectChildren_w2 sW 9) :=
  bad (collectChildren_only sW 9), ((ob 2), none), { tape := [ok (ob 2), ok (ob 4), is 1, ok (.int 40), ok (.at 0 []), ok (ob 5), ok (ob 5), item (ob 0), ok (ob 0), ok (tupV [(ob 4)])] }
/-- A `ForkingMixIn.collect_children` that keeps a child that another part of the program has waited for -/
theorem collectChildren_wrong3 : Refuted (collectChildren_only sW 9) (collectChildren_w3 sW 9) :=
  bad (collectChildren_only sW 9), ((ob 0), (some (.at 1 [0]))), { tape := [ok (ob 1), ok (ob 0), is 40, ok (ob 4), no, ok (ob 1), ok (ob 4), ok (ob 2), item (ob 1), err "ChildProcessError" 2, ok (ob 1), ok (ob 1), err "OSError" 0] }
/-- A `ForkingMixIn.collect_children` that lets one child more than the limit run -/
theorem collectChildren_wrong4 : Refuted (collectChildren_only sW 9) (collectChildren_w4 sW 9) :=
  bad (collectChildren_only sW 9), ((ob 1), (some (.at 1 [0]))), { tape := [ok (ob 4), ok (ob 3), is 40, ok (.int 40), ok (ob 4), ok (tupV [(ob 4)])] }
/-- A `ForkingMixIn.collect_children` that does not have the step `_.copy()`, as if it gave None, no or 0 -/
theorem collectChildren_wrong5 : Refuted (collectChildren_only sW 9) (collectChildren (skip "_.copy()" sW) 9) :=
  bad (collectChildren_only sW 9), ((ob 1), none), { tape := [ok (ob 1), ok (.at 0 []), is 0, ok (.int 1), ok (ob 2), ok (ob 2), ok (ob 5), {}] }
/-- A `ForkingMixIn.handle_timeout` that waits for all children -/
theorem forkTimeout_wrong1 : Refuted (forkTimeout_only sW) (forkTimeout_w1 sW) :=
  bad (forkTimeout_only sW), (ob 0), { tape := [ok (ob 4)] }
/-- A `ForkingMixIn.handle_timeout` that does nothing, as BaseServer does -/
theorem forkTimeout_wrong2 : Refuted (forkTimeout_only sW) (forkTimeout_w2 sW) :=
  bad (forkTimeout_only sW), (ob 0), { tape := [ok (ob 4)] }
/-- A `ForkingMixIn.handle_timeout` that does not have the step `_.collect_children()`, as if it gave None, no or 0 -/
theorem forkTimeout_wrong3 : Refuted (forkTimeout_only sW) (forkTimeout (skip "_.collect_children()" sW)) :=
  bad (forkTimeout_only sW), (ob 0), { tape := [ok (ob 4)] }
/-- A `ForkingMixIn.service_actions` that waits for all children -/
theorem forkActions_wrong1 : Refuted (forkActions_only sW) (forkActions_w1 sW) :=
  bad (forkActions_only sW), (ob 4), { tape := [ok (ob 3)] }
/-- A `ForkingMixIn.service_actions` that does nothing, as BaseServer does -/
theorem forkActions_wrong2 : Refuted (forkActions_only sW) (forkActions_w2 sW) :=
  bad (forkActions_only sW), (ob 4), { tape := [ok (ob 3)] }
/-- A `ForkingMixIn.service_actions` that does not have the step `_.collect_children()`, as if it gave None, no or 0 -/
theorem forkActions_wrong3 : Refuted (forkActions_only sW) (forkActions (skip "_.collect_children()" sW)) :=
  bad (forkActions_only sW), (ob 4), { tape := [ok (ob 3)] }
/-- A `ForkingMixIn.process_request` that does not remember the child, which stays a zombie -/
theorem forkProcess_wrong1 : Refuted (forkProcess_only sW) (forkProcess_w1 sW) :=
  bad (forkProcess_only sW), ((ob 4), (ob 3), (ob 4)), { tape := [ok (.int 77), ok (ob 2), ok (.at 0 []), ok (ob 3), ok (ob 4)] }
/-- A `ForkingMixIn.process_request` that shuts the connection down in the parent, before the child has answered -/
theorem forkProcess_wrong2 : Refuted (forkProcess_only sW) (forkProcess_w2 sW) :=
  bad (forkProcess_only sW), ((ob 4), (ob 3), (ob 4)), { tape := [ok (.int 77), ok (ob 2), ok (.at 0 []), ok (ob 3), ok (ob 4)] }
/-- A `ForkingMixIn.process_request` that ends with the status 0 after an error too -/
theorem forkProcess_wrong3 : Refuted (forkProcess_only sW) (forkProcess_w3 sW) :=
  bad (forkProcess_only sW), ((ob 5), (ob 3), (ob 1)), { tape := [ok (.int 0), err "OSError" 1, ok (ob 0), ok (ob 1), ok (ob 5)] }
/-- A `ForkingMixIn.process_request` that goes on as a second server after an error in `shutdown_request` -/
theorem forkProcess_wrong4 : Refuted (forkProcess_only sW) (forkProcess_w4 sW) :=
  bad (forkProcess_only sW), ((ob 0), (ob 2), (ob 3)), { tape := [ok (.int 0), ok (ob 0), err "OSError" 1, ok (ob 3)] }
/-- A `ForkingMixIn.process_request` that does not have the step `os.fork()`, as if it gave None, no or 0 -/
theorem forkProcess_wrong5 : Refuted (forkProcess_only sW) (forkProcess (skip "os.fork()" sW)) :=
  bad (forkProcess_only sW), ((ob 0), (ob 2), (ob 2)), { tape := [err "OSError" 0] }
/-- A `ForkingMixIn.server_close` that never waits -/
theorem forkServerClose_wrong1 : Refuted (forkServerClose_only sW) (forkServerClose_w1 sW) :=
  bad (forkServerClose_only sW), (ob 0), { tape := [ok (ob 5), ok (.at 1 [0]), ok (ob 3)] }
/-- A `ForkingMixIn.server_close` that leaves the socket open -/
theorem forkServerClose_wrong2 : Refuted (forkServerClose_only sW) (forkServerClose_w2 sW) :=
  bad (forkServerClose_only sW), (ob 0), { tape := [ok (ob 5), ok (.at 1 [0]), ok (ob 3)] }
/-- A `ForkingMixIn.server_close` that waits before the socket is closed -/
theorem forkServerClose_wrong3 : Refuted (forkServerClose_only sW) (forkServerClose_w3 sW) :=
  bad (forkServerClose_only sW), (ob 0), { tape := [ok (ob 5), ok (.at 1 [0]), ok (ob 3)] }
/-- A `ForkingMixIn.server_close` that does not have the step `super().server_close()`, as if it gave None, no or 0 -/
theorem forkServerClose_wrong4 : Refuted (forkServerClose_only sW) (forkServerClose (skip "super().server_close()" sW)) :=
  bad (forkServerClose_only sW), (ob 0), { tape := [ok (ob 5), ok (.at 1 [0]), ok (ob 3)] }
/-- A `_Threads.append` that keeps daemon threads too, and `join` would wait for them -/
theorem threadsAppend_wrong1 : Refuted (threadsAppend_only sW) (threadsAppend_w1 sW) :=
  bad (threadsAppend_only sW), ((ob 5), (ob 0)), { tape := [ok (ob 3), ok (.at 1 [1])] }
/-- A `_Threads.append` that never drops threads that have ended -/
theorem threadsAppend_wrong2 : Refuted (threadsAppend_only sW) (threadsAppend_w2 sW) :=
  bad (threadsAppend_only sW), ((ob 5), (ob 0)), { tape := [ok (ob 3), ok (.at 1 [1])] }
/-- A `_Threads.append` that does not have the step `_.reap()`, as if it gave None, no or 0 -/
theorem threadsAppend_wrong3 : Refuted (threadsAppend_only sW) (threadsAppend (skip "_.reap()" sW)) :=
  bad (threadsAppend_only sW), ((ob 5), (ob 0)), { tape := [ok (ob 3), ok (.at 1 [1])] }
/-- A `_Threads.pop_all` that keeps the threads in the list -/
theorem threadsPopAll_wrong1 : Refuted (threadsPopAll_only sW) (threadsPopAll_w1 sW) :=
  bad (threadsPopAll_only sW), (ob 2), { tape := [ok (ob 0), ok (ob 3)] }
/-- A `_Threads.pop_all` that gives the list itself, which is empty then -/
theorem threadsPopAll_wrong2 : Refuted (threadsPopAll_only sW) (threadsPopAll_w2 sW) :=
  bad (threadsPopAll_only sW), (ob 2), { tape := [ok (ob 0), ok (ob 3)] }
/-- A `_Threads.pop_all` that does not have the step `_[:]`, as if it gave None, no or 0 -/
theorem threadsPopAll_wrong3 : Refuted (threadsPopAll_only sW) (threadsPopAll (skip "_[:]" sW)) :=
  bad (threadsPopAll_only sW), (ob 2), { tape := [ok (ob 0), ok (ob 3)] }
/-- A `_Threads.join` that goes over the list itself -/
theorem threadsJoin_wrong1 : Refuted (threadsJoin_only sW 9) (threadsJoin_w1 sW 9) :=
  bad (threadsJoin_only sW 9), (ob 0), { tape := [ok (ob 1), ok (ob 4), {}] }
/-- A `_Threads.join` that asks only whether they have ended -/
theorem threadsJoin_wrong2 : Refuted (threadsJoin_only sW 9) (threadsJoin_w2 sW 9) :=
  bad (threadsJoin_only sW 9), (ob 2), { tape := [ok (ob 0), ok (ob 1), item (ob 4), ok (ob 2), {}] }
/-- A `_Threads.join` that does not have the step `_.pop_all()`, as if it gave None, no or 0 -/
theorem threadsJoin_wrong3 : Refuted (threadsJoin_only sW 9) (threadsJoin (skip "_.pop_all()" sW) 9) :=
  bad (threadsJoin_only sW 9), (ob 0), { tape := [ok (ob 1), ok (ob 4), {}] }
/-- A `_Threads.reap` that keeps those that have ended -/
theorem threadsReap_wrong1 : Refuted (threadsReap_only sW 9) (threadsReap_w1 sW 9) :=
  bad (threadsReap_only sW 9), (ob 3), { tape := [ok (ob 2), item (ob 5), ok (ob 1), yes, {}, ok (ob 0)] }
/-- A `_Threads.reap` that turns the order round -/
theorem threadsReap_wrong2 : Refuted (threadsReap_only sW 9) (threadsReap_w2 sW 9) :=
  bad (threadsReap_only sW 9), (ob 0), { tape := [ok (ob 0), item (ob 2), ok (ob 4), yes, item (ob 0), ok (ob 5), yes, {}, ok (ob 3)] }
/-- A `_Threads.reap` that does not have the step `_.is_alive()`, as if it gave None, no or 0 -/
theorem threadsReap_wrong3 : Refuted (threadsReap_only sW 9) (threadsReap (skip "_.is_alive()" sW) 9) :=
  bad (threadsReap_only sW 9), (ob 1), { tape := [ok (ob 3), item (ob 5), err "OSError" 0] }
/-- A `_NoThreads.append` that gives the thread -/
theorem noThreadsAppend_wrong1 : Refuted (noThreadsAppend_only sW) (noThreadsAppend_w1 sW) :=
  bad (noThreadsAppend_only sW), ((ob 1), (ob 5)), { tape := [] }
/-- A `_NoThreads.append` that does not know None as None -/
theorem noThreadsAppend_wrong2 : Refuted (noThreadsAppend_only sW) (noThreadsAppend (noNone sW)) :=
  bad (noThreadsAppend_only sW), ((ob 1), (ob 5)), { tape := [] }
/-- A `_NoThreads.join` that gives itself -/
theorem noThreadsJoin_wrong1 : Refuted (noThreadsJoin_only sW) (noThreadsJoin_w1 sW) :=
  bad (noThreadsJoin_only sW), (ob 4), { tape := [] }
/-- A `_NoThreads.join` that does not know None as None -/
theorem noThreadsJoin_wrong2 : Refuted (noThreadsJoin_only sW) (noThreadsJoin (noNone sW)) :=
  bad (noThreadsJoin_only sW), (ob 4), { tape := [] }
/-- A `ThreadingMixIn.process_request_thread` that leaves the connection open -/
theorem threadRun_wrong1 : Refuted (threadRun_only sW) (threadRun_w1 sW) :=
  bad (threadRun_only sW), ((ob 3), (ob 2), (ob 1)), { tape := [ok (ob 3), ok (ob 0)] }
/-- A `ThreadingMixIn.process_request_thread` that lets an exception end the thread without `handle_error` -/
theorem threadRun_wrong2 : Refuted (threadRun_only sW) (threadRun_w2 sW) :=
  bad (threadRun_only sW), ((ob 5), (ob 2), (ob 2)), { tape := [err "OSError" 2, ok (ob 1), ok (ob 0)] }
/-- A `ThreadingMixIn.process_request_thread` that goes on after a SystemExit or KeyboardInterrupt too, with a message -/
theorem threadRun_wrong3 : Refuted (threadRun_only sW) (threadRun_w3 sW) :=
  bad (threadRun_only sW), ((ob 4), (ob 0), (ob 0)), { tape := [err "SystemExit" 1, ok (ob 3)] }
/-- A `ThreadingMixIn.process_request_thread` that does not have the step `_.finish_request(_, _)`, as if it gave None, no or 0 -/
theorem threadRun_wrong4 : Refuted (threadRun_only sW) (threadRun (skip "_.finish_request(_, _)" sW)) :=
  bad (threadRun_only sW), ((ob 3), (ob 2), (ob 1)), { tape := [ok (ob 3), ok (ob 0)] }
/-- A `ThreadingMixIn.process_request` that does not start the thread -/
theorem threadProcess_wrong1 : Refuted (threadProcess_only sW) (threadProcess_w1 sW) :=
  bad (threadProcess_only sW), ((ob 5), (ob 3), (ob 0)), { tape := [ok (.at 1 [0]), ok (ob 4), ok (ob 1), ok (ob 5), ok (ob 0), ok (ob 1), ok (ob 0), ok (ob 4)] }
/-- A `ThreadingMixIn.process_request` that runs the request itself, in the thread of the server -/
theorem threadProcess_wrong2 : Refuted (threadProcess_only sW) (threadProcess_w2 sW) :=
  bad (threadProcess_only sW), ((ob 5), (ob 3), (ob 0)), { tape := [ok (.at 1 [0]), ok (ob 4), ok (ob 1), ok (ob 5), ok (ob 0), ok (ob 1), ok (ob 0), ok (ob 4)] }
/-- A `ThreadingMixIn.process_request` that sets `daemon` after the thread is started, which is an error -/
theorem threadProcess_wrong3 : Refuted (threadProcess_only sW) (threadProcess_w3 sW) :=
  bad (threadProcess_only sW), ((ob 5), (ob 4), (ob 0)), { tape := [ok (.at 1 [0]), ok (ob 4), ok (ob 2), ok (ob 0), err "OSError" 0] }
/-- A `ThreadingMixIn.process_request` that does not remember the thread, so that `server_close` does not wait for it -/
theorem threadProcess_wrong4 : Refuted (threadProcess_only sW) (threadProcess_w4 sW) :=
  bad (threadProcess_only sW), ((ob 5), (ob 3), (ob 0)), { tape := [ok (.at 1 [0]), ok (ob 4), ok (ob 1), ok (ob 5), ok (ob 0), ok (ob 1), ok (ob 0), ok (ob 4)] }
/-- A `ThreadingMixIn.process_request` that does not have the step `vars(_)`, as if it gave None, no or 0 -/
theorem threadProcess_wrong5 : Refuted (threadProcess_only sW) (threadProcess (skip "vars(_)" sW)) :=
  bad (threadProcess_only sW), ((ob 5), (ob 0), (ob 4)), { tape := [ok (.at 1 [1]), err "OSError" 1] }
/-- A `ThreadingMixIn.server_close` that does not wait for the threads -/
theorem threadServerClose_wrong1 : Refuted (threadServerClose_only sW) (threadServerClose_w1 sW) :=
  bad (threadServerClose_only sW), (ob 2), { tape := [ok (ob 3), ok (ob 0), ok (ob 5)] }
/-- A `ThreadingMixIn.server_close` that waits before the socket is closed -/
theorem threadServerClose_wrong2 : Refuted (threadServerClose_only sW) (threadServerClose_w2 sW) :=
  bad (threadServerClose_only sW), (ob 2), { tape := [ok (ob 3), ok (ob 0), ok (ob 5)] }
/-- A `ThreadingMixIn.server_close` that does not have the step `super().server_close()`, as if it gave None, no or 0 -/
theorem threadServerClose_wrong3 : Refuted (threadServerClose_only sW) (threadServerClose (skip "super().server_close()" sW)) :=
  bad (threadServerClose_only sW), (ob 2), { tape := [ok (ob 3), ok (ob 0), ok (ob 5)] }
/-- A `BaseRequestHandler.__init__` that does not finish after an error of `handle` -/
theorem handlerInit_wrong1 : Refuted (handlerInit_only sW) (handlerInit_w1 sW) :=
  bad (handlerInit_only sW), ((ob 2), (ob 3), (ob 5), (ob 2)), { tape := [ok (ob 1), ok (ob 2), ok (ob 2), ok (ob 1), err "OSError" 1, ok (ob 4)] }
/-- A `BaseRequestHandler.__init__` that exchanges the request and the server -/
theorem handlerInit_wrong2 : Refuted (handlerInit_only sW) (handlerInit_w2 sW) :=
  bad (handlerInit_only sW), ((ob 3), (ob 4), (ob 3), (ob 5)), { tape := [err "OSError" 1] }
/-- A `BaseRequestHandler.__init__` that handles before `setup` -/
theorem handlerInit_wrong3 : Refuted (handlerInit_only sW) (handlerInit_w3 sW) :=
  bad (handlerInit_only sW), ((ob 0), (ob 4), (ob 4), (ob 1)), { tape := [ok (ob 5), ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 0), ok (ob 3)] }
/-- A `BaseRequestHandler.__init__` that does not have the step `_.setup()`, as if it gave None, no or 0 -/
theorem handlerInit_wrong4 : Refuted (handlerInit_only sW) (handlerInit (skip "_.setup()" sW)) :=
  bad (handlerInit_only sW), ((ob 0), (ob 4), (ob 4), (ob 1)), { tape := [ok (ob 5), ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 0), ok (ob 3)] }
/-- A `BaseRequestHandler.setup` that gives the handler -/
theorem handlerSetup_wrong1 : Refuted (handlerSetup_only sW) (handlerSetup_w1 sW) :=
  bad (handlerSetup_only sW), (ob 5), { tape := [] }
/-- A `BaseRequestHandler.setup` that does not know None as None -/
theorem handlerSetup_wrong2 : Refuted (handlerSetup_only sW) (handlerSetup (noNone sW)) :=
  bad (handlerSetup_only sW), (ob 5), { tape := [] }
/-- A `BaseRequestHandler.handle` that gives the handler -/
theorem handlerHandle_wrong1 : Refuted (handlerHandle_only sW) (handlerHandle_w1 sW) :=
  bad (handlerHandle_only sW), (ob 1), { tape := [] }
/-- A `BaseRequestHandler.handle` that does not know None as None -/
theorem handlerHandle_wrong2 : Refuted (handlerHandle_only sW) (handlerHandle (noNone sW)) :=
  bad (handlerHandle_only sW), (ob 1), { tape := [] }
/-- A `BaseRequestHandler.finish` that gives the handler -/
theorem handlerFinish_wrong1 : Refuted (handlerFinish_only sW) (handlerFinish_w1 sW) :=
  bad (handlerFinish_only sW), (ob 3), { tape := [] }
/-- A `BaseRequestHandler.finish` that does not know None as None -/
theorem handlerFinish_wrong2 : Refuted (handlerFinish_only sW) (handlerFinish (noNone sW)) :=
  bad (handlerFinish_only sW), (ob 3), { tape := [] }
/-- A `StreamRequestHandler.setup` that takes the size of the buffer for reading also for writing -/
theorem streamSetup_wrong1 : Refuted (streamSetup_only sW) (streamSetup_w1 sW) :=
  bad (streamSetup_only sW), (ob 1), { tape := [ok (ob 5), ok (ob 0), ok (.at 0 []), ok (ob 5), no, ok (ob 5), ok (ob 0), ok (ob 4), ok (ob 5), ok (.int (-1)), ok (ob 2), ok (.int 0), ok (ob 0), ok (ob 3)] }
/-- A `StreamRequestHandler.setup` that does not set the timeout -/
theorem streamSetup_wrong2 : Refuted (streamSetup_only sW) (streamSetup_w2 sW) :=
  bad (streamSetup_only sW), (ob 0), { tape := [ok (ob 2), ok (ob 4), err "OSError" 2] }
/-- A `StreamRequestHandler.setup` that opens both files for reading -/
theorem streamSetup_wrong3 : Refuted (streamSetup_only sW) (streamSetup_w3 sW) :=
  bad (streamSetup_only sW), (ob 1), { tape := [ok (ob 5), ok (ob 0), ok (.at 0 []), ok (ob 5), no, ok (ob 5), ok (ob 0), ok (ob 4), ok (ob 5), ok (.int (-1)), ok (ob 2), ok (.int 0), ok (ob 0), ok (ob 3)] }
/-- A `StreamRequestHandler.setup` that writes through a buffer when the size is 0 -/
theorem streamSetup_wrong4 : Refuted (streamSetup_only sW) (streamSetup_w4 sW) :=
  bad (streamSetup_only sW), (ob 1), { tape := [ok (ob 5), ok (ob 2), ok (.at 0 []), ok (ob 1), no, ok (ob 2), ok (.int (-1)), ok (ob 2), ok (ob 4), ok (.int 0), ok (ob 2), ok (ob 0), ok (ob 1)] }
/-- A `StreamRequestHandler.setup` that does not have the step `_.makefile(_, _)`, as if it gave None, no or 0 -/
theorem streamSetup_wrong5 : Refuted (streamSetup_only sW) (streamSetup (skip "_.makefile(_, _)" sW)) :=
  bad (streamSetup_only sW), (ob 1), { tape := [ok (ob 5), ok (ob 2), ok (.at 0 []), ok (ob 1), no, ok (ob 2), ok (.int (-1)), ok (ob 2), ok (ob 4), ok (.int 0), ok (ob 2), ok (ob 0), ok (ob 1)] }
/-- A `StreamRequestHandler.finish` that lets an OSError of `flush` go on, so that nothing is closed -/
theorem streamFinish_wrong1 : Refuted (streamFinish_only sW) (streamFinish_w1 sW) :=
  bad (streamFinish_only sW), (ob 0), { tape := [ok (ob 2), ok (ob 2), no, err "OSError" 0, err "OSError" 1] }
/-- A `StreamRequestHandler.finish` that flushes a file that is closed, which is a ValueError -/
theorem streamFinish_wrong2 : Refuted (streamFinish_only sW) (streamFinish_w2 sW) :=
  bad (streamFinish_only sW), (ob 1), { tape := [ok (ob 1), ok (ob 2), err "OSError" 0] }
/-- A `StreamRequestHandler.finish` that leaves `rfile` open -/
theorem streamFinish_wrong3 : Refuted (streamFinish_only sW) (streamFinish_w3 sW) :=
  bad (streamFinish_only sW), (ob 0), { tape := [ok (ob 1), ok (ob 3), yes, ok (ob 5), ok (ob 5), ok (ob 3), ok (ob 4)] }
/-- A `StreamRequestHandler.finish` that does not have the step `_.flush()`, as if it gave None, no or 0 -/
theorem streamFinish_wrong4 : Refuted (streamFinish_only sW) (streamFinish (skip "_.flush()" sW)) :=
  bad (streamFinish_only sW), (ob 3), { tape := [ok (ob 2), ok (ob 5), no, ok (ob 5), err "ValueError" 0] }
/-- A `_SocketWriter.__init__` that stores it under another name -/
theorem writerInit_wrong1 : Refuted (writerInit_only sW) (writerInit_w1 sW) :=
  bad (writerInit_only sW), ((ob 4), (ob 1)), { tape := [ok (ob 3)] }
/-- A `_SocketWriter.__init__` that does not have the step `_sock`, as if it gave None, no or 0 -/
theorem writerInit_wrong2 : Refuted (writerInit_only sW) (writerInit (skip "_sock" sW)) :=
  bad (writerInit_only sW), ((ob 4), (ob 1)), { tape := [ok (ob 3)] }
/-- A `_SocketWriter.writable` that says no -/
theorem writerWritable_wrong1 : Refuted (writerWritable_only sW) (writerWritable_w1 sW) :=
  bad (writerWritable_only sW), (ob 4), { tape := [] }
/-- A `_SocketWriter.write` that sends only a part, as `send` does -/
theorem writerWrite_wrong1 : Refuted (writerWrite_only sW) (writerWrite_w1 sW) :=
  bad (writerWrite_only sW), ((ob 3), (ob 1)), { tape := [ok (ob 1), err "OSError" 1] }
/-- A `_SocketWriter.write` that gives the number of items -/
theorem writerWrite_wrong2 : Refuted (writerWrite_only sW) (writerWrite_w2 sW) :=
  bad (writerWrite_only sW), ((ob 1), (ob 0)), { tape := [ok (ob 4), ok (ob 3), ok (ob 2), ok (ob 0), ok (ob 4), ok (ob 4)] }
/-- A `_SocketWriter.write` that does not send -/
theorem writerWrite_wrong3 : Refuted (writerWrite_only sW) (writerWrite_w3 sW) :=
  bad (writerWrite_only sW), ((ob 3), (ob 1)), { tape := [ok (ob 1), err "OSError" 1] }
/-- A `_SocketWriter.write` that does not have the step `_.sendall(_)`, as if it gave None, no or 0 -/
theorem writerWrite_wrong4 : Refuted (writerWrite_only sW) (writerWrite (skip "_.sendall(_)" sW)) :=
  bad (writerWrite_only sW), ((ob 3), (ob 1)), { tape := [ok (ob 1), err "OSError" 1] }
/-- A `_SocketWriter.fileno` that gives the socket itself -/
theorem writerFileno_wrong1 : Refuted (writerFileno_only sW) (writerFileno_w1 sW) :=
  bad (writerFileno_only sW), (ob 4), { tape := [ok (ob 4), ok (ob 3)] }
/-- A `_SocketWriter.fileno` that asks itself -/
theorem writerFileno_wrong2 : Refuted (writerFileno_only sW) (writerFileno_w2 sW) :=
  bad (writerFileno_only sW), (ob 4), { tape := [ok (ob 3), ok (ob 0)] }
/-- A `_SocketWriter.fileno` that does not have the step `_.fileno()`, as if it gave None, no or 0 -/
theorem writerFileno_wrong3 : Refuted (writerFileno_only sW) (writerFileno (skip "_.fileno()" sW)) :=
  bad (writerFileno_only sW), (ob 4), { tape := [ok (ob 4), ok (ob 3)] }
/-- A `DatagramRequestHandler.setup` that begins the answer with the packet -/
theorem gramSetup_wrong1 : Refuted (gramSetup_only sW) (gramSetup_w1 sW) :=
  bad (gramSetup_only sW), (ob 2), { tape := [ok (ob 3), ok (tupV [(ob 4), (ob 3)]), ok (ob 1), ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 0), ok (ob 0), ok (ob 5)] }
/-- A `DatagramRequestHandler.setup` that exchanges the packet and the socket -/
theorem gramSetup_wrong2 : Refuted (gramSetup_only sW) (gramSetup_w2 sW) :=
  bad (gramSetup_only sW), (ob 2), { tape := [ok (ob 3), ok (tupV [(ob 1), (ob 0)]), err "OSError" 0] }
/-- A `DatagramRequestHandler.setup` that does not have the step `_(_)`, as if it gave None, no or 0 -/
theorem gramSetup_wrong3 : Refuted (gramSetup_only sW) (gramSetup (skip "_(_)" sW)) :=
  bad (gramSetup_only sW), (ob 0), { tape := [ok (ob 2), ok (tupV [(ob 4), (ob 1)]), ok (ob 1), ok (ob 1), ok (ob 5), err "OSError" 1] }
/-- A `DatagramRequestHandler.finish` that sends the packet back -/
theorem gramFinish_wrong1 : Refuted (gramFinish_only sW) (gramFinish_w1 sW) :=
  bad (gramFinish_only sW), (ob 5), { tape := [ok (ob 5), err "OSError" 2] }
/-- A `DatagramRequestHandler.finish` that sends it to nobody named -/
theorem gramFinish_wrong2 : Refuted (gramFinish_only sW) (gramFinish_w2 sW) :=
  bad (gramFinish_only sW), (ob 0), { tape := [ok (ob 2), ok (ob 1), ok (ob 3), ok (ob 4), ok (ob 0)] }
/-- A `DatagramRequestHandler.finish` that does not have the step `_.getvalue()`, as if it gave None, no or 0 -/
theorem gramFinish_wrong3 : Refuted (gramFinish_only sW) (gramFinish (skip "_.getvalue()" sW)) :=
  bad (gramFinish_only sW), (ob 0), { tape := [ok (ob 2), ok (ob 1), ok (ob 3), ok (ob 4), ok (ob 0)] }
/-- A `__getattr__` that does not warn -/
theorem modGetattr_wrong1 : Refuted (modGetattr_only sW) (modGetattr_w1 sW) :=
  bad (modGetattr_only sW), (ob 0), { tape := [yes, ok (ob 0), ok (ob 0)] }
/-- A `__getattr__` that announces the wrong version -/
theorem modGetattr_wrong2 : Refuted (modGetattr_only sW) (modGetattr_w2 sW) :=
  bad (modGetattr_only sW), (ob 0), { tape := [yes, ok (ob 0), ok (ob 0)] }
/-- A `__getattr__` that gives None for an unknown name -/
theorem modGetattr_wrong3 : Refuted (modGetattr_only sW) (modGetattr_w3 sW) :=
  bad (modGetattr_only sW), (tx ""), { tape := [] }
/-- A `__getattr__` that does not have the step `_ == _`, as if it gave None, no or 0 -/
theorem modGetattr_wrong4 : Refuted (modGetattr_only sW) (modGetattr (skip "_ == _" sW)) :=
  bad (modGetattr_only sW), (ob 0), { tape := [no, txt ""] }
end PyLean.CoreLibs.SockServMod
