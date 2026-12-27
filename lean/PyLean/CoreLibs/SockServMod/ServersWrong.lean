import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.SockServMod.Tape0
import PyLean.CoreLibs.SockServMod.ServersSpec
import PyLean.CoreLibs.SockServMod.ServersWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.SockServMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `BaseServer.__init__` that starts with a request to shut down, so that `serve_forever` ends at once -/
theorem baseInit_wrong1 : Refuted (baseInit_only sW) (baseInit_w1 sW) :=
  bad (baseInit_only sW), ((ob 5), (ob 0), (ob 1)), { tape := [ok (ob 1), ok (ob 0), ok (ob 0), ok (ob 3), ok (ob 3)] }
/-- A `BaseServer.__init__` that exchanges the address and the class -/
theorem baseInit_wrong2 : Refuted (baseInit_only sW) (baseInit_w2 sW) :=
  bad (baseInit_only sW), ((ob 0), (ob 3), (ob 5)), { tape := [err "OSError" 0] }
/-- A `BaseServer.__init__` that does not have the step `threading.Event()`, as if it gave None, no or 0 -/
theorem baseInit_wrong3 : Refuted (baseInit_only sW) (baseInit (skip "threading.Event()" sW)) :=
  bad (baseInit_only sW), ((ob 5), (ob 0), (ob 1)), { tape := [ok (ob 1), ok (ob 0), ok (ob 0), ok (ob 3), ok (ob 3)] }
/-- A `BaseServer.server_activate` that gives the server -/
theorem baseActivate_wrong1 : Refuted (baseActivate_only sW) (baseActivate_w1 sW) :=
  bad (baseActivate_only sW), (ob 1), { tape := [] }
/-- A `BaseServer.server_activate` that does not know None as None -/
theorem baseActivate_wrong2 : Refuted (baseActivate_only sW) (baseActivate (noNone sW)) :=
  bad (baseActivate_only sW), (ob 1), { tape := [] }
/-- A `BaseServer.serve_forever` that handles a request that is ready after a shutdown too -/
theorem serveForever_wrong1 : Refuted (serveForever_only sW 9) (serveForever_w1 sW 9) :=
  bad (serveForever_only sW 9), ((ob 1), (some (.at 0 []))), { tape := [ok (ob 5), ok (ob 0), ok (ob 2), ok (ob 2), ok (ob 5), ok (.at 1 [0]), ok (ob 4), ok (.at 1 [1]), ok (ob 2), ok (ob 1), ok (ob 2), ok (ob 2)] }
/-- A `BaseServer.serve_forever` that does not reset the request to shut down, so that the next call ends at once -/
theorem serveForever_wrong2 : Refuted (serveForever_only sW 9) (serveForever_w2 sW 9) :=
  bad (serveForever_only sW 9), ((ob 3), (some (.at 0 []))), { tape := [ok (ob 4), ok (ob 5), err "OSError" 2, ok (ob 5), ok (ob 4), ok (ob 2)] }
/-- A `BaseServer.serve_forever` that does not tell `shutdown` that it has ended -/
theorem serveForever_wrong3 : Refuted (serveForever_only sW 9) (serveForever_w3 sW 9) :=
  bad (serveForever_only sW 9), ((ob 3), (some (.at 0 []))), { tape := [ok (ob 4), ok (ob 5), err "OSError" 2, ok (ob 5), ok (ob 4), ok (ob 2)] }
/-- A `BaseServer.serve_forever` that handles requests only when nothing is ready -/
theorem serveForever_wrong4 : Refuted (serveForever_only sW 9) (serveForever_w4 sW 9) :=
  bad (serveForever_only sW 9), ((ob 1), (some (.at 0 []))), { tape := [ok (ob 0), ok (ob 2), ok (ob 2), ok (ob 2), ok (ob 0), ok (.at 1 [0]), ok (ob 1), ok (.at 1 [0]), no, ok (ob 1), ok (.at 1 [1]), ok (ob 2), ok (ob 3), ok (ob 3), ok (ob 3)] }
/-- A `BaseServer.serve_forever` that does not have the step `_.clear()`, as if it gave None, no or 0 -/
theorem serveForever_wrong5 : Refuted (serveForever_only sW 9) (serveForever (skip "_.clear()" sW) 9) :=
  bad (serveForever_only sW 9), ((ob 4), (some (.at 0 []))), { tape := [ok (ob 2), err "OSError" 2] }
/-- A `BaseServer.shutdown` that waits before it asks for the end -/
theorem shutdownIt_wrong1 : Refuted (shutdownIt_only sW) (shutdownIt_w1 sW) :=
  bad (shutdownIt_only sW), (ob 5), { tape := [ok (ob 5), ok (ob 2), ok (ob 1)] }
/-- A `BaseServer.shutdown` that does not wait -/
theorem shutdownIt_wrong2 : Refuted (shutdownIt_only sW) (shutdownIt_w2 sW) :=
  bad (shutdownIt_only sW), (ob 5), { tape := [ok (ob 5), ok (ob 2), ok (ob 1)] }
/-- A `BaseServer.shutdown` that does not have the step `_.wait()`, as if it gave None, no or 0 -/
theorem shutdownIt_wrong3 : Refuted (shutdownIt_only sW) (shutdownIt (skip "_.wait()" sW)) :=
  bad (shutdownIt_only sW), (ob 5), { tape := [ok (ob 5), ok (ob 2), ok (ob 1)] }
/-- A `BaseServer.service_actions` that gives the server -/
theorem baseActions_wrong1 : Refuted (baseActions_only sW) (baseActions_w1 sW) :=
  bad (baseActions_only sW), (ob 5), { tape := [] }
/-- A `BaseServer.service_actions` that does not know None as None -/
theorem baseActions_wrong2 : Refuted (baseActions_only sW) (baseActions (noNone sW)) :=
  bad (baseActions_only sW), (ob 5), { tape := [] }
/-- A `BaseServer.handle_request` that gives up after the first `select` that gives nothing, also if it was too early -/
theorem handleRequest_wrong1 : Refuted (handleRequest_only sW 9) (handleRequest_w1 sW 9) :=
  bad (handleRequest_only sW 9), (ob 1), { tape := [ok (ob 2), ok (.int 5), ok (.at 0 []), ok (ob 3), ok (ob 0), ok (ob 2), ok (ob 0), ok (ob 2), ok (ob 1), no, ok (ob 4), ok (.int 2), ok (ob 2), yes, ok (ob 3), ok (ob 4)] }
/-- A `BaseServer.handle_request` that waits for the longer of the two times -/
theorem handleRequest_wrong2 : Refuted (handleRequest_only sW 9) (handleRequest_w2 sW 9) :=
  bad (handleRequest_only sW 9), (ob 1), { tape := [ok (ob 5), ok (.int 0), ok (.int 0), ok (.int 5), err "OSError" 0] }
/-- A `BaseServer.handle_request` that does not look at the timeout of the socket -/
theorem handleRequest_wrong3 : Refuted (handleRequest_only sW 9) (handleRequest_w3 sW 9) :=
  bad (handleRequest_only sW 9), (ob 4), { tape := [ok (ob 5), ok (.int 5), ok (.int 0), err "OSError" 0] }
/-- A `BaseServer.handle_request` that does not have the step `_ServerSelector()`, as if it gave None, no or 0 -/
theorem handleRequest_wrong4 : Refuted (handleRequest_only sW 9) (handleRequest (skip "_ServerSelector()" sW) 9) :=
  bad (handleRequest_only sW 9), (ob 1), { tape := [ok (ob 2), ok (.at 0 []), ok (.int 0), ok (ob 0), ok (ob 1), err "ValueError" 1] }
/-- A `BaseServer._handle_request_noblock` that leaves the request open after an error -/
theorem handleNoblock_wrong1 : Refuted (handleNoblock_only sW) (handleNoblock_w1 sW) :=
  bad (handleNoblock_only sW), (ob 4), { tape := [ok (tupV [(ob 0), (ob 1)]), ok (ob 5), yes, err "OSError" 2, ok (ob 1), ok (ob 3)] }
/-- A `BaseServer._handle_request_noblock` that leaves a request open that is refused -/
theorem handleNoblock_wrong2 : Refuted (handleNoblock_only sW) (handleNoblock_w2 sW) :=
  bad (handleNoblock_only sW), (ob 5), { tape := [ok (tupV [(ob 4), (ob 3)]), ok (ob 2), no, ok (ob 4)] }
/-- A `BaseServer._handle_request_noblock` that goes on after a KeyboardInterrupt -/
theorem handleNoblock_wrong3 : Refuted (handleNoblock_only sW) (handleNoblock_w3 sW) :=
  bad (handleNoblock_only sW), (ob 4), { tape := [ok (tupV [(ob 4), (ob 4)]), ok (ob 0), yes, err "SystemExit" 0, ok (ob 5)] }
/-- A `BaseServer._handle_request_noblock` that does not ask `verify_request` -/
theorem handleNoblock_wrong4 : Refuted (handleNoblock_only sW) (handleNoblock_w4 sW) :=
  bad (handleNoblock_only sW), (ob 3), { tape := [ok (tupV [(ob 5), (ob 0)]), ok (ob 3), yes, ok (ob 1)] }
/-- A `BaseServer._handle_request_noblock` that does not have the step `_.get_request()`, as if it gave None, no or 0 -/
theorem handleNoblock_wrong5 : Refuted (handleNoblock_only sW) (handleNoblock (skip "_.get_request()" sW)) :=
  bad (handleNoblock_only sW), (ob 5), { tape := [ok (ob 5), ok (tupV [(ob 1)])] }
/-- A `BaseServer.handle_timeout` that gives the server -/
theorem baseTimeout_wrong1 : Refuted (baseTimeout_only sW) (baseTimeout_w1 sW) :=
  bad (baseTimeout_only sW), (ob 3), { tape := [] }
/-- A `BaseServer.handle_timeout` that does not know None as None -/
theorem baseTimeout_wrong2 : Refuted (baseTimeout_only sW) (baseTimeout (noNone sW)) :=
  bad (baseTimeout_only sW), (ob 3), { tape := [] }
/-- A `BaseServer.verify_request` that refuses each request -/
theorem baseVerify_wrong1 : Refuted (baseVerify_only sW) (baseVerify_w1 sW) :=
  bad (baseVerify_only sW), ((ob 5), (ob 0), (ob 5)), { tape := [] }
/-- A `BaseServer.process_request` that closes the request before it is handled -/
theorem baseProcess_wrong1 : Refuted (baseProcess_only sW) (baseProcess_w1 sW) :=
  bad (baseProcess_only sW), ((ob 5), (ob 1), (ob 3)), { tape := [ok (ob 3), ok (ob 2)] }
/-- A `BaseServer.process_request` that does not close the request -/
theorem baseProcess_wrong2 : Refuted (baseProcess_only sW) (baseProcess_w2 sW) :=
  bad (baseProcess_only sW), ((ob 5), (ob 1), (ob 3)), { tape := [ok (ob 3), ok (ob 2)] }
/-- A `BaseServer.process_request` that does not have the step `_.finish_request(_, _)`, as if it gave None, no or 0 -/
theorem baseProcess_wrong3 : Refuted (baseProcess_only sW) (baseProcess (skip "_.finish_request(_, _)" sW)) :=
  bad (baseProcess_only sW), ((ob 5), (ob 1), (ob 3)), { tape := [ok (ob 3), ok (ob 2)] }
/-- A `BaseServer.server_close` that gives the server -/
theorem baseServerClose_wrong1 : Refuted (baseServerClose_only sW) (baseServerClose_w1 sW) :=
  bad (baseServerClose_only sW), (ob 4), { tape := [] }
/-- A `BaseServer.server_close` that does not know None as None -/
theorem baseServerClose_wrong2 : Refuted (baseServerClose_only sW) (baseServerClose (noNone sW)) :=
  bad (baseServerClose_only sW), (ob 4), { tape := [] }
/-- A `BaseServer.finish_request` that exchanges the request and the address -/
theorem baseFinish_wrong1 : Refuted (baseFinish_only sW) (baseFinish_w1 sW) :=
  bad (baseFinish_only sW), ((ob 0), (ob 0), (ob 2)), { tape := [ok (ob 5)] }
/-- A `BaseServer.finish_request` that does not make a handler -/
theorem baseFinish_wrong2 : Refuted (baseFinish_only sW) (baseFinish_w2 sW) :=
  bad (baseFinish_only sW), ((ob 0), (ob 0), (ob 2)), { tape := [ok (ob 5)] }
/-- A `BaseServer.finish_request` that does not have the step `_.RequestHandlerClass(_, _, _)`, as if it gave None, no or 0 -/
theorem baseFinish_wrong3 : Refuted (baseFinish_only sW) (baseFinish (skip "_.RequestHandlerClass(_, _, _)" sW)) :=
  bad (baseFinish_only sW), ((ob 0), (ob 0), (ob 2)), { tape := [ok (ob 5)] }
/-- A `BaseServer.shutdown_request` that calls itself -/
theorem baseShutdownRequest_wrong1 : Refuted (baseShutdownRequest_only sW) (baseShutdownRequest_w1 sW) :=
  bad (baseShutdownRequest_only sW), ((ob 0), (ob 4)), { tape := [ok (ob 0)] }
/-- A `BaseServer.shutdown_request` that closes the server -/
theorem baseShutdownRequest_wrong2 : Refuted (baseShutdownRequest_only sW) (baseShutdownRequest_w2 sW) :=
  bad (baseShutdownRequest_only sW), ((ob 0), (ob 4)), { tape := [ok (ob 0)] }
/-- A `BaseServer.shutdown_request` that does not have the step `_.close_request(_)`, as if it gave None, no or 0 -/
theorem baseShutdownRequest_wrong3 : Refuted (baseShutdownRequest_only sW) (baseShutdownRequest (skip "_.close_request(_)" sW)) :=
  bad (baseShutdownRequest_only sW), ((ob 0), (ob 4)), { tape := [ok (ob 0)] }
/-- A `BaseServer.close_request` that gives the request -/
theorem baseCloseRequest_wrong1 : Refuted (baseCloseRequest_only sW) (baseCloseRequest_w1 sW) :=
  bad (baseCloseRequest_only sW), ((ob 0), (ob 0)), { tape := [] }
/-- A `BaseServer.close_request` that does not know None as None -/
theorem baseCloseRequest_wrong2 : Refuted (baseCloseRequest_only sW) (baseCloseRequest (noNone sW)) :=
  bad (baseCloseRequest_only sW), ((ob 0), (ob 0)), { tape := [] }
/-- A `BaseServer.handle_error` that names the request in place of the address -/
theorem baseError_wrong1 : Refuted (baseError_only sW) (baseError_w1 sW) :=
  bad (baseError_only sW), ((ob 4), (ob 0), (ob 2)), { tape := [ok (ob 0), err "OSError" 1] }
/-- A `BaseServer.handle_error` that prints no traceback -/
theorem baseError_wrong2 : Refuted (baseError_only sW) (baseError_w2 sW) :=
  bad (baseError_only sW), ((ob 0), (ob 1), (ob 4)), { tape := [ok (ob 0), ok (ob 5), ok (ob 1), ok (ob 2), ok (ob 3)] }
/-- A `BaseServer.handle_error` that prints to the standard output -/
theorem baseError_wrong3 : Refuted (baseError_only sW) (baseError_w3 sW) :=
  bad (baseError_only sW), ((ob 3), (ob 3), (ob 2)), { tape := [err "OSError" 1] }
/-- A `BaseServer.handle_error` that does not have the step `print(_, file=_)`, as if it gave None, no or 0 -/
theorem baseError_wrong4 : Refuted (baseError_only sW) (baseError (skip "print(_, file=_)" sW)) :=
  bad (baseError_only sW), ((ob 3), (ob 3), (ob 2)), { tape := [err "OSError" 1] }
/-- A `BaseServer.__enter__` that gives None -/
theorem baseEnter_wrong1 : Refuted (baseEnter_only sW) (baseEnter_w1 sW) :=
  bad (baseEnter_only sW), (ob 3), { tape := [] }
/-- A `BaseServer.__exit__` that gives what `server_close` gives -/
theorem baseExit_wrong1 : Refuted (baseExit_only sW) (baseExit_w1 sW) :=
  bad (baseExit_only sW), ((ob 1), (tupV [])), { tape := [ok (ob 2)] }
/-- A `BaseServer.__exit__` that asks the loop to end in place of closing -/
theorem baseExit_wrong2 : Refuted (baseExit_only sW) (baseExit_w2 sW) :=
  bad (baseExit_only sW), ((ob 1), (tupV [])), { tape := [ok (ob 2)] }
/-- A `BaseServer.__exit__` that does not have the step `_.server_close()`, as if it gave None, no or 0 -/
theorem baseExit_wrong3 : Refuted (baseExit_only sW) (baseExit (skip "_.server_close()" sW)) :=
  bad (baseExit_only sW), ((ob 1), (tupV [])), { tape := [ok (ob 2)] }
/-- A `TCPServer.__init__` that leaves the socket open after an error -/
theorem tcpInit_wrong1 : Refuted (tcpInit_only sW) (tcpInit_w1 sW) :=
  bad (tcpInit_only sW), ((ob 5), (ob 4), (ob 1), none), { tape := [ok (ob 2), ok (ob 1), ok (ob 5), ok (ob 1), ok (ob 2), err "OSError" 0, ok (ob 4)] }
/-- A `TCPServer.__init__` that closes only after an OSError -/
theorem tcpInit_wrong2 : Refuted (tcpInit_only sW) (tcpInit_w2 sW) :=
  bad (tcpInit_only sW), ((ob 0), (ob 2), (ob 4), none), { tape := [ok (ob 1), ok (ob 0), ok (ob 5), ok (ob 1), ok (ob 2), err "ValueError" 0, ok (ob 2)] }
/-- A `TCPServer.__init__` that listens before it has an address -/
theorem tcpInit_wrong3 : Refuted (tcpInit_only sW) (tcpInit_w3 sW) :=
  bad (tcpInit_only sW), ((ob 5), (ob 5), (ob 4), none), { tape := [ok (ob 4), ok (ob 5), ok (ob 0), ok (ob 2), ok (ob 0), ok (ob 4), ok (ob 3)] }
/-- A `TCPServer.__init__` that does not have the step `BaseServer.__init__(_, _, _)`, as if it gave None, no or 0 -/
theorem tcpInit_wrong4 : Refuted (tcpInit_only sW) (tcpInit (skip "BaseServer.__init__(_, _, _)" sW)) :=
  bad (tcpInit_only sW), ((ob 3), (ob 1), (ob 3), (some (.at 0 []))), { tape := [err "OSError" 0] }
/-- A `TCPServer.server_bind` that keeps the address that was given, as with the port 0 -/
theorem tcpBind_wrong1 : Refuted (tcpBind_only sW) (tcpBind_w1 sW) :=
  bad (tcpBind_only sW), (ob 2), { tape := [ok (ob 5), no, ok (ob 0), no, ok (ob 4), ok (ob 0), ok (ob 3), ok (ob 5), ok (ob 5), ok (ob 4)] }
/-- A `TCPServer.server_bind` that reuses the port for each family, which Linux refuses for AF_UNIX -/
theorem tcpBind_wrong2 : Refuted (tcpBind_only sW) (tcpBind_w2 sW) :=
  bad (tcpBind_only sW), (ob 4), { tape := [ok (ob 3), no, ok (ob 3), yes, yes, err "OSError" 1] }
/-- A `TCPServer.server_bind` that reuses the port when only the address may be reused -/
theorem tcpBind_wrong3 : Refuted (tcpBind_only sW) (tcpBind_w3 sW) :=
  bad (tcpBind_only sW), (ob 3), { tape := [ok (ob 5), yes, no, err "OSError" 1] }
/-- A `TCPServer.server_bind` that does not have the step `_.setsockopt(_, _, _)`, as if it gave None, no or 0 -/
theorem tcpBind_wrong4 : Refuted (tcpBind_only sW) (tcpBind (skip "_.setsockopt(_, _, _)" sW)) :=
  bad (tcpBind_only sW), (ob 3), { tape := [ok (ob 4), yes, yes, ok (ob 0), err "OSError" 0] }
/-- A `TCPServer.server_activate` that listens without the size of the queue -/
theorem tcpActivate_wrong1 : Refuted (tcpActivate_only sW) (tcpActivate_w1 sW) :=
  bad (tcpActivate_only sW), (ob 2), { tape := [ok (ob 4), ok (ob 1), ok (ob 5)] }
/-- A `TCPServer.server_activate` that does nothing, as UDPServer does -/
theorem tcpActivate_wrong2 : Refuted (tcpActivate_only sW) (tcpActivate_w2 sW) :=
  bad (tcpActivate_only sW), (ob 2), { tape := [ok (ob 4), ok (ob 1), ok (ob 5)] }
/-- A `TCPServer.server_activate` that does not have the step `_.listen(_)`, as if it gave None, no or 0 -/
theorem tcpActivate_wrong3 : Refuted (tcpActivate_only sW) (tcpActivate (skip "_.listen(_)" sW)) :=
  bad (tcpActivate_only sW), (ob 2), { tape := [ok (ob 4), ok (ob 1), ok (ob 5)] }
/-- A `TCPServer.server_close` that shuts the socket down only -/
theorem tcpServerClose_wrong1 : Refuted (tcpServerClose_only sW) (tcpServerClose_w1 sW) :=
  bad (tcpServerClose_only sW), (ob 4), { tape := [ok (ob 0), ok (ob 3)] }
/-- A `TCPServer.server_close` that calls itself -/
theorem tcpServerClose_wrong2 : Refuted (tcpServerClose_only sW) (tcpServerClose_w2 sW) :=
  bad (tcpServerClose_only sW), (ob 4), { tape := [ok (ob 0), ok (ob 3)] }
/-- A `TCPServer.server_close` that does not have the step `_.close()`, as if it gave None, no or 0 -/
theorem tcpServerClose_wrong3 : Refuted (tcpServerClose_only sW) (tcpServerClose (skip "_.close()" sW)) :=
  bad (tcpServerClose_only sW), (ob 4), { tape := [ok (ob 0), ok (ob 3)] }
/-- A `TCPServer.fileno` that gives the socket itself -/
theorem tcpFileno_wrong1 : Refuted (tcpFileno_only sW) (tcpFileno_w1 sW) :=
  bad (tcpFileno_only sW), (ob 1), { tape := [ok (ob 1), ok (ob 0)] }
/-- A `TCPServer.fileno` that asks itself -/
theorem tcpFileno_wrong2 : Refuted (tcpFileno_only sW) (tcpFileno_w2 sW) :=
  bad (tcpFileno_only sW), (ob 2), { tape := [ok (ob 0), ok (ob 2)] }
/-- A `TCPServer.fileno` that does not have the step `_.fileno()`, as if it gave None, no or 0 -/
theorem tcpFileno_wrong3 : Refuted (tcpFileno_only sW) (tcpFileno (skip "_.fileno()" sW)) :=
  bad (tcpFileno_only sW), (ob 1), { tape := [ok (ob 1), ok (ob 0)] }
/-- A `TCPServer.get_request` that asks itself -/
theorem tcpGetRequest_wrong1 : Refuted (tcpGetRequest_only sW) (tcpGetRequest_w1 sW) :=
  bad (tcpGetRequest_only sW), (ob 3), { tape := [ok (ob 5), ok (ob 1)] }
/-- A `TCPServer.get_request` that gives the socket of the server -/
theorem tcpGetRequest_wrong2 : Refuted (tcpGetRequest_only sW) (tcpGetRequest_w2 sW) :=
  bad (tcpGetRequest_only sW), (ob 3), { tape := [ok (ob 5), ok (ob 1)] }
/-- A `TCPServer.get_request` that does not have the step `_.accept()`, as if it gave None, no or 0 -/
theorem tcpGetRequest_wrong3 : Refuted (tcpGetRequest_only sW) (tcpGetRequest (skip "_.accept()" sW)) :=
  bad (tcpGetRequest_only sW), (ob 3), { tape := [ok (ob 5), ok (ob 1)] }
/-- A `TCPServer.shutdown_request` that lets an OSError go on, so that a request that the client has closed stays open -/
theorem tcpShutdownRequest_wrong1 : Refuted (tcpShutdownRequest_only sW) (tcpShutdownRequest_w1 sW) :=
  bad (tcpShutdownRequest_only sW), ((ob 3), (ob 2)), { tape := [err "OSError" 0, ok (ob 4)] }
/-- A `TCPServer.shutdown_request` that closes without `shutdown`, so that a copy in a child keeps the connection open -/
theorem tcpShutdownRequest_wrong2 : Refuted (tcpShutdownRequest_only sW) (tcpShutdownRequest_w2 sW) :=
  bad (tcpShutdownRequest_only sW), ((ob 1), (ob 1)), { tape := [ok (ob 5), ok (ob 2)] }
/-- A `TCPServer.shutdown_request` that shuts the other direction down -/
theorem tcpShutdownRequest_wrong3 : Refuted (tcpShutdownRequest_only sW) (tcpShutdownRequest_w3 sW) :=
  bad (tcpShutdownRequest_only sW), ((ob 1), (ob 1)), { tape := [ok (ob 5), ok (ob 2)] }
/-- A `TCPServer.shutdown_request` that does not have the step `_.shutdown(_)`, as if it gave None, no or 0 -/
theorem tcpShutdownRequest_wrong4 : Refuted (tcpShutdownRequest_only sW) (tcpShutdownRequest (skip "_.shutdown(_)" sW)) :=
  bad (tcpShutdownRequest_only sW), ((ob 1), (ob 1)), { tape := [ok (ob 5), ok (ob 2)] }
/-- A `TCPServer.close_request` that closes the server -/
theorem tcpCloseRequest_wrong1 : Refuted (tcpCloseRequest_only sW) (tcpCloseRequest_w1 sW) :=
  bad (tcpCloseRequest_only sW), ((ob 3), (ob 5)), { tape := [ok (ob 3)] }
/-- A `TCPServer.close_request` that does nothing -/
theorem tcpCloseRequest_wrong2 : Refuted (tcpCloseRequest_only sW) (tcpCloseRequest_w2 sW) :=
  bad (tcpCloseRequest_only sW), ((ob 3), (ob 5)), { tape := [ok (ob 3)] }
/-- A `TCPServer.close_request` that does not have the step `_.close()`, as if it gave None, no or 0 -/
theorem tcpCloseRequest_wrong3 : Refuted (tcpCloseRequest_only sW) (tcpCloseRequest (skip "_.close()" sW)) :=
  bad (tcpCloseRequest_only sW), ((ob 3), (ob 5)), { tape := [ok (ob 3)] }
/-- A `UDPServer.get_request` that gives the data without the socket, so that no answer can be sent -/
theorem udpGetRequest_wrong1 : Refuted (udpGetRequest_only sW) (udpGetRequest_w1 sW) :=
  bad (udpGetRequest_only sW), (ob 3), { tape := [ok (ob 5), ok (ob 5), ok (tupV [(ob 2), (ob 2)]), ok (ob 2)] }
/-- A `UDPServer.get_request` that exchanges the data and the address -/
theorem udpGetRequest_wrong2 : Refuted (udpGetRequest_only sW) (udpGetRequest_w2 sW) :=
  bad (udpGetRequest_only sW), (ob 4), { tape := [ok (ob 5), ok (ob 5), ok (tupV [(ob 4), (ob 3)]), ok (ob 5)] }
/-- A `UDPServer.get_request` that does not have the step `_.recvfrom(_)`, as if it gave None, no or 0 -/
theorem udpGetRequest_wrong3 : Refuted (udpGetRequest_only sW) (udpGetRequest (skip "_.recvfrom(_)" sW)) :=
  bad (udpGetRequest_only sW), (ob 3), { tape := [ok (ob 2), ok (ob 4), ok (ob 3), ok (tupV [(ob 3)])] }
/-- A `UDPServer.server_activate` that gives the server -/
theorem udpActivate_wrong1 : Refuted (udpActivate_only sW) (udpActivate_w1 sW) :=
  bad (udpActivate_only sW), (ob 3), { tape := [] }
/-- A `UDPServer.server_activate` that does not know None as None -/
theorem udpActivate_wrong2 : Refuted (udpActivate_only sW) (udpActivate (noNone sW)) :=
  bad (udpActivate_only sW), (ob 3), { tape := [] }
/-- A `UDPServer.shutdown_request` that calls itself -/
theorem udpShutdownRequest_wrong1 : Refuted (udpShutdownRequest_only sW) (udpShutdownRequest_w1 sW) :=
  bad (udpShutdownRequest_only sW), ((ob 2), (ob 2)), { tape := [ok (ob 2)] }
/-- A `UDPServer.shutdown_request` that closes the server -/
theorem udpShutdownRequest_wrong2 : Refuted (udpShutdownRequest_only sW) (udpShutdownRequest_w2 sW) :=
  bad (udpShutdownRequest_only sW), ((ob 2), (ob 2)), { tape := [ok (ob 2)] }
/-- A `UDPServer.shutdown_request` that does not have the step `_.close_request(_)`, as if it gave None, no or 0 -/
theorem udpShutdownRequest_wrong3 : Refuted (udpShutdownRequest_only sW) (udpShutdownRequest (skip "_.close_request(_)" sW)) :=
  bad (udpShutdownRequest_only sW), ((ob 2), (ob 2)), { tape := [ok (ob 2)] }
/-- A `UDPServer.close_request` that gives the request -/
theorem udpCloseRequest_wrong1 : Refuted (udpCloseRequest_only sW) (udpCloseRequest_w1 sW) :=
  bad (udpCloseRequest_only sW), ((ob 0), (ob 0)), { tape := [] }
/-- A `UDPServer.close_request` that does not know None as None -/
theorem udpCloseRequest_wrong2 : Refuted (udpCloseRequest_only sW) (udpCloseRequest (noNone sW)) :=
  bad (udpCloseRequest_only sW), ((ob 0), (ob 0)), { tape := [] }
end PyLean.CoreLibs.SockServMod
