import PyLean.TextLibs.Lf.WrongDefs
import PyLean.TextLibs.Lf.Tape
import PyLean.TextLibs.Lf.FileSpec
import PyLean.TextLibs.Lf.DictSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/logging/config.py that it is named after. -/

namespace PyLean.TextLibs.Lf
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (gl)
open PyLean.TextLibs.Op (forget again mute none_)
open PyLean.CoreLibs.Cli (cs)

/-- `listen` is not `listenStarts`. -/
theorem lflisten_wrong1 : Refuted (listen_only fW) (listenStarts fW) :=
  bad (listen_only fW), (some none_, some none_), { tape := [ok (ob 0)] }

/-- `listen`: None is not known as None -/
theorem lflisten_wrong2 : Refuted (listen_only fW) (listen (noNone fW)) :=
  bad (listen_only fW), (some none_, none), { tape := [ok (ob 5)] }

/-- `listen`: without `Server(_, _, _, _)`, as if it gave None, no or 0 -/
theorem lflisten_wrong3 : Refuted (listen_only fW) (listen (skip "Server(_, _, _, _)" fW)) :=
  bad (listen_only fW), (some none_, some none_), { tape := [ok (ob 0)] }

/-- `listen`: the arguments of `Server(_, _, _, _)` the other way round -/
theorem lflisten_wrong4 : Refuted (listen_only fW) (listen (turn "Server(_, _, _, _)" fW)) :=
  bad (listen_only fW), (some none_, some none_), { tape := [ok (ob 0)] }

/-- `ConfigStreamHandler.handle` is not `takeFirst`. -/
theorem lfConfigStreamHandler_handle_wrong1 : Refuted (serveOne_only fW fuel) (takeFirst fW) :=
  bad (serveOne_only fW fuel), (ob 5), { tape := [ok (ob 4), ok (ob 2), is 4, ok (ob 4), ok (ob 3), ok (ob 5), ok (ob 3), { raise := some (errV "ValueError" 2) }] }

/-- `ConfigStreamHandler.handle`: the opposite of what `isinstance(_, dict)` says -/
theorem lfConfigStreamHandler_handle_wrong2 : Refuted (serveOne_only fW fuel) (serveOne (deny "isinstance(_, dict)" fW) fuel) :=
  bad (serveOne_only fW fuel), (ob 1), { tape := [ok (ob 1), ok (ob 0), is 4, ok (ob 3), ok (ob 5), ok (ob 4), ok (ob 5), is 4, no, ok (ob 4), {}, ok (ob 4), ok (ob 5), ok (ob 0), yes, { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `ConfigStreamHandler.handle`: None is not known as None -/
theorem lfConfigStreamHandler_handle_wrong3 : Refuted (serveOne_only fW fuel) (serveOne (noNone fW) fuel) :=
  bad (serveOne_only fW fuel), (ob 3), { tape := [ok (ob 0), ok (ob 1), is 4, ok (ob 2), ok (ob 4), ok (ob 5), ok (ob 0), is 4, no, ok (ob 5), {}, ok (ob 3), { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `ConfigStreamHandler.handle`: without `_(_)`, as if it gave None, no or 0 -/
theorem lfConfigStreamHandler_handle_wrong4 : Refuted (serveOne_only fW fuel) (serveOne (skip "_(_)" fW) fuel) :=
  bad (serveOne_only fW fuel), (ob 1), { tape := [ok (ob 3), ok (ob 1), is 4, ok (ob 0), ok (ob 2), ok (ob 1), ok (ob 1), is 9, no, ok (ob 1), ok (ob 0), ok (ob 2), {}, ok (ob 2), ok (ob 0), ok (ob 3), { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `ConfigSocketReceiver.__init__`: the opposite of what `_ == _` says -/
theorem lfConfigSocketReceiver___init___wrong1 : Refuted (recvInit_only fW fuel) (recvInit (deny "_ == _" fW) fuel) :=
  bad (recvInit_only fW fuel), (ob 5, ⟨none, some none_, some none_, none, some none_⟩), { tape := [ok (ob 0), ok (ob 0), { stop := false, o := ob 4 }, ok (ob 0), yes, { raise := some (errV "OSError" 0) }] }

/-- `ConfigSocketReceiver.__init__`: no `except OSError` -/
theorem lfConfigSocketReceiver___init___wrong2 : Refuted (recvInit_only fW fuel) (recvInit (lose "OSError" fW) fuel) :=
  bad (recvInit_only fW fuel), (ob 2, ⟨none, some (ob 4), some (ob 0), some (ob 5), some none_⟩), { tape := [{ raise := some (errV "OSError" 2) }, ok (ob 3), ok (ob 4), { raise := some (errV "ValueError" 1) }] }

/-- `ConfigSocketReceiver.__init__`: without `_.__enter__()`, as if it gave None, no or 0 -/
theorem lfConfigSocketReceiver___init___wrong3 : Refuted (recvInit_only fW fuel) (recvInit (skip "_.__enter__()" fW) fuel) :=
  bad (recvInit_only fW fuel), (ob 2, ⟨none, some (ob 4), some (ob 0), some (ob 5), some none_⟩), { tape := [{ raise := some (errV "OSError" 2) }, ok (ob 3), ok (ob 4), { raise := some (errV "ValueError" 1) }] }

/-- `ConfigSocketReceiver.__init__`: `timeout` is not set -/
theorem lfConfigSocketReceiver___init___wrong4 : Refuted (recvInit_only fW fuel) (recvInit (skip "timeout" fW) fuel) :=
  bad (recvInit_only fW fuel), (ob 1, ⟨some none_, none, some none_, some none_, some (ob 5)⟩), { tape := [{ raise := some (errV "OSError" 2) }, ok (ob 1), ok (ob 2), ok (ob 2), ok (ob 5), ok (ob 4), ok (ob 2), ok (ob 5), ok (ob 2)] }

/-- `ConfigSocketReceiver.serve_until_stopped`: each truth is taken for its opposite -/
theorem lfConfigSocketReceiver_serve_until_stopped_wrong1 : Refuted (serve_only fW fuel) (serve (denyAll fW) fuel) :=
  bad (serve_only fW fuel), (ob 5), { tape := [ok (ob 0), { raise := some (errV "ValueError" 2) }] }

/-- `ConfigSocketReceiver.serve_until_stopped`: without `_.__enter__()`, as if it gave None, no or 0 -/
theorem lfConfigSocketReceiver_serve_until_stopped_wrong2 : Refuted (serve_only fW fuel) (serve (skip "_.__enter__()" fW) fuel) :=
  bad (serve_only fW fuel), (ob 2), { tape := [ok (ob 1), ok (ob 3), ok (ob 3), ok (ob 5), ok (tupV [(ob 1), (ob 0), (ob 2)]), no, ok (ob 2), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `ConfigSocketReceiver.serve_until_stopped`: 1 in place of 0 -/
theorem lfConfigSocketReceiver_serve_until_stopped_wrong3 : Refuted (serve_only fW fuel) (serve (int' 0 1 fW) fuel) :=
  bad (serve_only fW fuel), (ob 5), { tape := [ok (ob 0), { raise := some (errV "ValueError" 2) }] }

/-- `ConfigSocketReceiver.serve_until_stopped`: the attribute `abort` has another name -/
theorem lfConfigSocketReceiver_serve_until_stopped_wrong4 : Refuted (serve_only fW fuel) (serve (swap "abort" "other" fW) fuel) :=
  bad (serve_only fW fuel), (ob 2), { tape := [ok (ob 0), ok (ob 4), ok (ob 4), ok (ob 5), ok (tupV [(ob 1), (ob 5), (ob 0)]), no, ok (ob 2), ok (ob 4), { raise := some (errV "KeyboardInterrupt" 0) }, { raise := some (errV "OSError" 0) }] }

/-- `Server.__init__`: without `threading.Event()`, as if it gave None, no or 0 -/
theorem lfServer___init___wrong1 : Refuted (threadInit_only fW) (threadInit (skip "threading.Event()" fW)) :=
  bad (threadInit_only fW), (ob 4, ob 3, ob 3, ob 3, ob 3), { tape := [ok (ob 5), ok (ob 4), ok (ob 5), ok (ob 4), ok (ob 2), { raise := some (errV "OSError" 1) }] }

/-- `Server.__init__`: `ready` is not set -/
theorem lfServer___init___wrong2 : Refuted (threadInit_only fW) (threadInit (skip "ready" fW)) :=
  bad (threadInit_only fW), (ob 2, ob 3, ob 5, ob 1, ob 2), { tape := [ok (ob 4), ok (ob 1), ok (ob 1), ok (ob 3), ok (ob 2), ok (ob 1), ok (ob 5)] }

/-- `Server.__init__`: the attribute `port` has another name -/
theorem lfServer___init___wrong3 : Refuted (threadInit_only fW) (threadInit (swap "port" "other" fW)) :=
  bad (threadInit_only fW), (ob 3, ob 5, ob 0, ob 4, ob 4), { tape := [ok (ob 2), ok (ob 0), ok (ob 2), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `Server.__init__`: all of it twice -/
theorem lfServer___init___wrong4 : Refuted (threadInit_only fW) (fun a => again (threadInit fW a)) :=
  bad (threadInit_only fW), (ob 2, ob 3, ob 5, ob 1, ob 2), { tape := [ok (ob 4), ok (ob 1), ok (ob 1), ok (ob 3), ok (ob 2), ok (ob 1), ok (ob 5)] }

/-- `Server.run` is not `readyLast`. -/
theorem lfServer_run_wrong1 : Refuted (threadRun_only fW) (readyLast fW) :=
  bad (threadRun_only fW), (ob 1), { tape := [ok (ob 2), ok (ob 1), ok (ob 1), ok (ob 2), ok (ob 0), ok (ob 4), ok (ob 5), no, { raise := some (errV "OSError" 1) }] }

/-- `Server.run`: `_ != _` in place of `_ == _` -/
theorem lfServer_run_wrong2 : Refuted (threadRun_only fW) (threadRun (swap "_ == _" "_ != _" fW)) :=
  bad (threadRun_only fW), (ob 5), { tape := [ok (ob 2), ok (ob 1), ok (ob 0), ok (ob 5), ok (ob 0), ok (ob 1), ok (ob 1), { raise := some (errV "ValueError" 0) }] }

/-- `Server.run`: without `_.__enter__()`, as if it gave None, no or 0 -/
theorem lfServer_run_wrong3 : Refuted (threadRun_only fW) (threadRun (skip "_.__enter__()" fW)) :=
  bad (threadRun_only fW), (ob 0), { tape := [ok (ob 4), ok (ob 5), ok (ob 5), ok (ob 2), ok (ob 5), ok (ob 2), ok (ob 4), no, ok (ob 2), ok (ob 5), ok (ob 2), ok (ob 1), {}, ok (ob 2), ok (ob 4)] }

/-- `Server.run`: `port` is not set -/
theorem lfServer_run_wrong4 : Refuted (threadRun_only fW) (threadRun (skip "port" fW)) :=
  bad (threadRun_only fW), (ob 5), { tape := [ok (ob 4), ok (ob 4), ok (ob 1), ok (ob 0), ok (ob 0), ok (ob 0), ok (ob 2), yes, ok (ob 3), ok (ob 5), { raise := some (errV "OSError" 2) }] }

/-- `stopListening` is not `stopKeeps`. -/
theorem lfstopListening_wrong1 : Refuted (stopListening_only fW) (stopKeeps fW) :=
  bad (stopListening_only fW), (), { tape := [ok (ob 0), ok (ob 0), ok (ob 4), yes, ok (ob 3), ok (ob 4), {}, ok (ob 3)] }

/-- `stopListening`: each truth is taken for its opposite -/
theorem lfstopListening_wrong2 : Refuted (stopListening_only fW) (stopListening (denyAll fW)) :=
  bad (stopListening_only fW), (), { tape := [ok (ob 4), ok (ob 0), ok (ob 5), no, ok (ob 4)] }

/-- `stopListening`: without `logging._lock`, as if it gave None, no or 0 -/
theorem lfstopListening_wrong3 : Refuted (stopListening_only fW) (stopListening (skip "logging._lock" fW)) :=
  bad (stopListening_only fW), (), { tape := [{ raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `stopListening`: `abort` is not set -/
theorem lfstopListening_wrong4 : Refuted (stopListening_only fW) (stopListening (skip "abort" fW)) :=
  bad (stopListening_only fW), (), { tape := [ok (ob 4), ok (ob 4), ok (ob 5), yes, ok (ob 2), { raise := some (errV "KeyboardInterrupt" 1) }, ok (ob 0)] }
end PyLean.TextLibs.Lf
