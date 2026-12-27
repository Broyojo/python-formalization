import PyLean.TextLibs.Lh.WrongDefs
import PyLean.TextLibs.Lh.FilesSpec
import PyLean.TextLibs.Lh.NetSpec
import PyLean.TextLibs.Lh.QueueSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/logging/handlers.py that it is named after. -/

namespace PyLean.TextLibs.Lh
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (gl)
open PyLean.TextLibs.Op (forget again mute none_)
open PyLean.CoreLibs.Cli (cs)

/-- `SocketHandler.__init__`: None is not known as None -/
theorem lhSocketHandler___init___wrong1 : Refuted (sockInit_only hW) (sockInit (noNone hW)) :=
  bad (sockInit_only hW), (ob 2, ob 0, none_), { tape := [ok (ob 1), ok (ob 1), ok (ob 1), { raise := some (errV "OSError" 0) }] }

/-- `SocketHandler.__init__`: without `logging.Handler.__init__(_)`, as if it gave None, no or 0 -/
theorem lhSocketHandler___init___wrong2 : Refuted (sockInit_only hW) (sockInit (skip "logging.Handler.__init__(_)" hW)) :=
  bad (sockInit_only hW), (ob 3, ob 1, none_), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `SocketHandler.__init__`: `port` is not set -/
theorem lhSocketHandler___init___wrong3 : Refuted (sockInit_only hW) (sockInit (skip "port" hW)) :=
  bad (sockInit_only hW), (ob 5, ob 2, none_), { tape := [ok (ob 4), ok (ob 5), { raise := some (errV "OSError" 1) }] }

/-- `SocketHandler.__init__`: the attribute `retryStart` has another name -/
theorem lhSocketHandler___init___wrong4 : Refuted (sockInit_only hW) (sockInit (swap "retryStart" "other" hW)) :=
  bad (sockInit_only hW), (ob 0, ob 4, none_), { tape := [ok (ob 5), ok (ob 5), ok (ob 2), ok (ob 1), ok (ob 3), ok (ob 0), ok (ob 0), { raise := some (errV "ValueError" 0) }] }

/-- `SocketHandler.makeSocket`: None is not known as None -/
theorem lhSocketHandler_makeSocket_wrong1 : Refuted (makeSocket_only hW) (makeSocket (noNone hW)) :=
  bad (makeSocket_only hW), (ob 2, some none_), { tape := [{}, { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `SocketHandler.makeSocket`: without `_.connect(_)`, as if it gave None, no or 0 -/
theorem lhSocketHandler_makeSocket_wrong2 : Refuted (makeSocket_only hW) (makeSocket (skip "_.connect(_)" hW)) :=
  bad (makeSocket_only hW), (ob 0, some none_), { tape := [{}, ok (ob 3), ok (ob 4), ok (ob 2), ok (ob 2)] }

/-- `SocketHandler.makeSocket`: the attribute `address` has another name -/
theorem lhSocketHandler_makeSocket_wrong3 : Refuted (makeSocket_only hW) (makeSocket (swap "address" "other" hW)) :=
  bad (makeSocket_only hW), (ob 4, some none_), { tape := [ok (ob 3), { raise := some (errV "OSError" 0) }] }

/-- `SocketHandler.makeSocket`: the arguments of `_.connect(_)` the other way round -/
theorem lhSocketHandler_makeSocket_wrong4 : Refuted (makeSocket_only hW) (makeSocket (turn "_.connect(_)" hW)) :=
  bad (makeSocket_only hW), (ob 0, some none_), { tape := [{}, ok (ob 3), ok (ob 4), ok (ob 2), ok (ob 2)] }

/-- `SocketHandler.createSocket` is not `createGrow`. -/
theorem lhSocketHandler_createSocket_wrong1 : Refuted (createSocket_only hW) (createGrow hW) :=
  bad (createSocket_only hW), (ob 3), { tape := [ok (ob 1), { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `SocketHandler.createSocket`: the opposite of what `_ > _` says -/
theorem lhSocketHandler_createSocket_wrong2 : Refuted (createSocket_only hW) (createSocket (deny "_ > _" hW)) :=
  bad (createSocket_only hW), (ob 5), { tape := [ok (ob 2), {}, { raise := some (errV "OSError" 0) }, ok (ob 0), ok (ob 5), ok (ob 0), ok (ob 0), ok (ob 1), ok (ob 0), ok (ob 1), yes, ok (ob 3), ok (ob 4), ok (ob 0), ok (ob 2), ok (ob 3)] }

/-- `SocketHandler.createSocket`: `except OSError` takes every exception -/
theorem lhSocketHandler_createSocket_wrong3 : Refuted (createSocket_only hW) (createSocket (grab "OSError" hW)) :=
  bad (createSocket_only hW), (ob 5), { tape := [ok (ob 1), {}, { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `SocketHandler.createSocket`: without `_.makeSocket()`, as if it gave None, no or 0 -/
theorem lhSocketHandler_createSocket_wrong4 : Refuted (createSocket_only hW) (createSocket (skip "_.makeSocket()" hW)) :=
  bad (createSocket_only hW), (ob 5), { tape := [ok (ob 1), {}, { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `SocketHandler.send` is not `sendTwice`. -/
theorem lhSocketHandler_send_wrong1 : Refuted (sockSend_only hW) (sendTwice hW) :=
  bad (sockSend_only hW), (ob 0, ob 3), { tape := [ok (ob 1), ok (ob 4), yes, ok (ob 0), { raise := some (errV "OSError" 1) }, ok (ob 2), ok (ob 2), ok (ob 2)] }

/-- `SocketHandler.send`: each truth is taken for its opposite -/
theorem lhSocketHandler_send_wrong2 : Refuted (sockSend_only hW) (sockSend (denyAll hW)) :=
  bad (sockSend_only hW), (ob 4, ob 1), { tape := [ok (ob 4), ok (ob 1), no] }

/-- `SocketHandler.send`: no `except OSError` -/
theorem lhSocketHandler_send_wrong3 : Refuted (sockSend_only hW) (sockSend (lose "OSError" hW)) :=
  bad (sockSend_only hW), (ob 0, ob 3), { tape := [ok (ob 4), ok (ob 3), yes, { raise := some (errV "OSError" 2) }, ok (ob 2), { raise := some (errV "ValueError" 2) }] }

/-- `SocketHandler.send`: without `_.sendall(_)`, as if it gave None, no or 0 -/
theorem lhSocketHandler_send_wrong4 : Refuted (sockSend_only hW) (sockSend (skip "_.sendall(_)" hW)) :=
  bad (sockSend_only hW), (ob 1, ob 1), { tape := [ok (ob 5), ok (ob 3), yes, ok (ob 2), ok (ob 0)] }

/-- `SocketHandler.makePickle`: each truth is taken for its opposite -/
theorem lhSocketHandler_makePickle_wrong1 : Refuted (makePickle_only hW) (makePickle (denyAll hW)) :=
  bad (makePickle_only hW), (ob 5, ob 1), { tape := [ok (ob 5), yes, { raise := some (errV "ValueError" 0) }] }

/-- `SocketHandler.makePickle`: None is not known as None -/
theorem lhSocketHandler_makePickle_wrong2 : Refuted (makePickle_only hW) (makePickle (noNone hW)) :=
  bad (makePickle_only hW), (ob 4, ob 4), { tape := [ok (ob 5), no, ok (ob 4), ok (ob 1), ok (ob 2), ok (ob 2), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `SocketHandler.makePickle`: without `dict(_)`, as if it gave None, no or 0 -/
theorem lhSocketHandler_makePickle_wrong3 : Refuted (makePickle_only hW) (makePickle (skip "dict(_)" hW)) :=
  bad (makePickle_only hW), (ob 1, ob 0), { tape := [ok (ob 4), no, ok (ob 0), { raise := some (errV "ValueError" 1) }] }

/-- `SocketHandler.makePickle`: the text `msgx` in place of `msg` -/
theorem lhSocketHandler_makePickle_wrong4 : Refuted (makePickle_only hW) (makePickle (text' "msg" "msgx" hW)) :=
  bad (makePickle_only hW), (ob 0, ob 5), { tape := [ok (ob 5), no, ok (ob 1), ok (ob 3), ok (ob 2), { raise := some (errV "OSError" 2) }] }

/-- `SocketHandler.handleError`: each truth is taken for its opposite -/
theorem lhSocketHandler_handleError_wrong1 : Refuted (sockError_only hW) (sockError (denyAll hW)) :=
  bad (sockError_only hW), (ob 3, ob 0), { tape := [ok (ob 4), no, ok (ob 1)] }

/-- `SocketHandler.handleError`: None is not known as None -/
theorem lhSocketHandler_handleError_wrong2 : Refuted (sockError_only hW) (sockError (noNone hW)) :=
  bad (sockError_only hW), (ob 2, ob 1), { tape := [ok (ob 4), yes, ok (ob 2), yes, ok (ob 4), ok (ob 1), ok (ob 3)] }

/-- `SocketHandler.handleError`: without `_.close()`, as if it gave None, no or 0 -/
theorem lhSocketHandler_handleError_wrong3 : Refuted (sockError_only hW) (sockError (skip "_.close()" hW)) :=
  bad (sockError_only hW), (ob 4, ob 0), { tape := [ok (ob 4), yes, ok (ob 1), yes, ok (ob 1), { raise := some (errV "ValueError" 0) }] }

/-- `SocketHandler.handleError`: `sock` is not set -/
theorem lhSocketHandler_handleError_wrong4 : Refuted (sockError_only hW) (sockError (skip "sock" hW)) :=
  bad (sockError_only hW), (ob 2, ob 1), { tape := [ok (ob 4), yes, ok (ob 2), yes, ok (ob 4), ok (ob 1), ok (ob 3)] }

/-- `SocketHandler.emit`: `except Exception` takes every exception -/
theorem lhSocketHandler_emit_wrong1 : Refuted (sockEmit_only hW) (sockEmit (grab "Exception" hW)) :=
  bad (sockEmit_only hW), (ob 1, ob 2), { tape := [{ raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `SocketHandler.emit`: without `_.send(_)`, as if it gave None, no or 0 -/
theorem lhSocketHandler_emit_wrong2 : Refuted (sockEmit_only hW) (sockEmit (skip "_.send(_)" hW)) :=
  bad (sockEmit_only hW), (ob 0, ob 0), { tape := [ok (ob 4), ok (ob 2)] }

/-- `SocketHandler.emit`: the arguments of `_.send(_)` the other way round -/
theorem lhSocketHandler_emit_wrong3 : Refuted (sockEmit_only hW) (sockEmit (turn "_.send(_)" hW)) :=
  bad (sockEmit_only hW), (ob 0, ob 0), { tape := [ok (ob 4), ok (ob 2)] }

/-- `SocketHandler.emit`: all of it twice -/
theorem lhSocketHandler_emit_wrong4 : Refuted (sockEmit_only hW) (fun a => again (sockEmit hW a)) :=
  bad (sockEmit_only hW), (ob 0, ob 0), { tape := [ok (ob 4), ok (ob 2)] }

/-- `SocketHandler.close` is not `closeFirst`. -/
theorem lhSocketHandler_close_wrong1 : Refuted (closeSock_only hW "sock") (closeFirst hW "sock") :=
  bad (closeSock_only hW "sock"), (ob 0), { tape := [ok (ob 0), ok (ob 0), ok (ob 2), yes, { raise := some (errV "KeyboardInterrupt" 2) }, ok (ob 3)] }

/-- `SocketHandler.close`: each truth is taken for its opposite -/
theorem lhSocketHandler_close_wrong2 : Refuted (closeSock_only hW "sock") (closeSock (denyAll hW) "sock") :=
  bad (closeSock_only hW "sock"), (ob 0), { tape := [ok (ob 0), ok (ob 5), ok (ob 3), no, ok (ob 0), ok (ob 0)] }

/-- `SocketHandler.close`: None is not known as None -/
theorem lhSocketHandler_close_wrong3 : Refuted (closeSock_only hW "sock") (closeSock (noNone hW) "sock") :=
  bad (closeSock_only hW "sock"), (ob 0), { tape := [ok (ob 0), ok (ob 0), ok (ob 2), yes, { raise := some (errV "KeyboardInterrupt" 2) }, ok (ob 3)] }

/-- `SocketHandler.close`: without `logging.Handler.close(_)`, as if it gave None, no or 0 -/
theorem lhSocketHandler_close_wrong4 : Refuted (closeSock_only hW "sock") (closeSock (skip "logging.Handler.close(_)" hW) "sock") :=
  bad (closeSock_only hW "sock"), (ob 0), { tape := [ok (ob 0), ok (ob 5), ok (ob 3), no, ok (ob 0), ok (ob 0)] }

/-- `DatagramHandler.__init__`: without `SocketHandler.__init__(_, _, _)`, as if it gave None, no or 0 -/
theorem lhDatagramHandler___init___wrong1 : Refuted (dgramInit_only hW) (dgramInit (skip "SocketHandler.__init__(_, _, _)" hW)) :=
  bad (dgramInit_only hW), (ob 2, ob 4, none_), { tape := [{ raise := some (errV "ValueError" 1) }] }

/-- `DatagramHandler.__init__`: `closeOnError` is not set -/
theorem lhDatagramHandler___init___wrong2 : Refuted (dgramInit_only hW) (dgramInit (skip "closeOnError" hW)) :=
  bad (dgramInit_only hW), (ob 5, ob 1, none_), { tape := [ok (ob 1), ok (ob 0)] }

/-- `DatagramHandler.__init__`: the attribute `closeOnError` has another name -/
theorem lhDatagramHandler___init___wrong3 : Refuted (dgramInit_only hW) (dgramInit (swap "closeOnError" "other" hW)) :=
  bad (dgramInit_only hW), (ob 5, ob 1, none_), { tape := [ok (ob 1), ok (ob 0)] }

/-- `DatagramHandler.__init__`: the arguments of `SocketHandler.__init__(_, _, _)` the other way round -/
theorem lhDatagramHandler___init___wrong4 : Refuted (dgramInit_only hW) (dgramInit (turn "SocketHandler.__init__(_, _, _)" hW)) :=
  bad (dgramInit_only hW), (ob 2, ob 4, none_), { tape := [{ raise := some (errV "ValueError" 1) }] }

/-- `DatagramHandler.makeSocket`: None is not known as None -/
theorem lhDatagramHandler_makeSocket_wrong1 : Refuted (dgramSocket_only hW) (dgramSocket (noNone hW)) :=
  bad (dgramSocket_only hW), (ob 0), { tape := [{}, ok (ob 2)] }

/-- `DatagramHandler.makeSocket`: without `socket.socket(_, _)`, as if it gave None, no or 0 -/
theorem lhDatagramHandler_makeSocket_wrong2 : Refuted (dgramSocket_only hW) (dgramSocket (skip "socket.socket(_, _)" hW)) :=
  bad (dgramSocket_only hW), (ob 0), { tape := [{}, ok (ob 2)] }

/-- `DatagramHandler.makeSocket`: the attribute `port` has another name -/
theorem lhDatagramHandler_makeSocket_wrong3 : Refuted (dgramSocket_only hW) (dgramSocket (swap "port" "other" hW)) :=
  bad (dgramSocket_only hW), (ob 5), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `DatagramHandler.makeSocket`: the arguments of `socket.socket(_, _)` the other way round -/
theorem lhDatagramHandler_makeSocket_wrong4 : Refuted (dgramSocket_only hW) (dgramSocket (turn "socket.socket(_, _)" hW)) :=
  bad (dgramSocket_only hW), (ob 0), { tape := [{}, ok (ob 2)] }

/-- `DatagramHandler.send`: None is not known as None -/
theorem lhDatagramHandler_send_wrong1 : Refuted (dgramSend_only hW) (dgramSend (noNone hW)) :=
  bad (dgramSend_only hW), (ob 3, ob 5), { tape := [{}, { raise := some (errV "OSError" 2) }] }

/-- `DatagramHandler.send`: without `_.sendto(_, _)`, as if it gave None, no or 0 -/
theorem lhDatagramHandler_send_wrong2 : Refuted (dgramSend_only hW) (dgramSend (skip "_.sendto(_, _)" hW)) :=
  bad (dgramSend_only hW), (ob 2, ob 2), { tape := [ok (ob 4), ok (ob 3), ok (ob 5), ok (ob 5)] }

/-- `DatagramHandler.send`: the attribute `sock` has another name -/
theorem lhDatagramHandler_send_wrong3 : Refuted (dgramSend_only hW) (dgramSend (swap "sock" "other" hW)) :=
  bad (dgramSend_only hW), (ob 1, ob 3), { tape := [{ raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `DatagramHandler.send`: the arguments of `_.sendto(_, _)` the other way round -/
theorem lhDatagramHandler_send_wrong4 : Refuted (dgramSend_only hW) (dgramSend (turn "_.sendto(_, _)" hW)) :=
  bad (dgramSend_only hW), (ob 2, ob 2), { tape := [ok (ob 4), ok (ob 3), ok (ob 5), ok (ob 5)] }

/-- `SysLogHandler.__init__`: None is not known as None -/
theorem lhSysLogHandler___init___wrong1 : Refuted (sysInit_only hW) (sysInit (noNone hW)) :=
  bad (sysInit_only hW), (ob 1, ⟨some none_, some none_, none, some (ob 4)⟩), { tape := [ok (ob 5), ok (ob 1), ok (ob 0), { raise := some (errV "ValueError" 0) }] }

/-- `SysLogHandler.__init__`: without `_.createSocket()`, as if it gave None, no or 0 -/
theorem lhSysLogHandler___init___wrong2 : Refuted (sysInit_only hW) (sysInit (skip "_.createSocket()" hW)) :=
  bad (sysInit_only hW), (ob 4, ⟨some none_, some none_, some none_, some none_⟩), { tape := [ok (ob 2), ok (ob 0), ok (ob 0), ok (ob 1), ok (ob 1), ok (ob 4), ok (ob 5)] }

/-- `SysLogHandler.__init__`: `timeout` is not set -/
theorem lhSysLogHandler___init___wrong3 : Refuted (sysInit_only hW) (sysInit (skip "timeout" hW)) :=
  bad (sysInit_only hW), (ob 0, ⟨some (ob 4), some none_, some (ob 5), some none_⟩), { tape := [ok (ob 2), ok (ob 3), ok (ob 1), ok (ob 0), { raise := some (errV "OSError" 2) }] }

/-- `SysLogHandler.__init__`: the attribute `socktype` has another name -/
theorem lhSysLogHandler___init___wrong4 : Refuted (sysInit_only hW) (sysInit (swap "socktype" "other" hW)) :=
  bad (sysInit_only hW), (ob 0, ⟨some (ob 4), some none_, some none_, some none_⟩), { tape := [ok (ob 1), ok (ob 2), ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `SysLogHandler._connect_unixsocket` is not `connectBoth`. -/
theorem lhSysLogHandler__connect_unixsocket_wrong1 : Refuted (connectUnix_only hW) (connectBoth hW) :=
  bad (connectUnix_only hW), (ob 3, ob 4), { tape := [ok (ob 2), ok (ob 0), ok (ob 3), { raise := some (errV "OSError" 2) }, ok (ob 4), ok (ob 2), { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `SysLogHandler._connect_unixsocket`: no `except OSError` -/
theorem lhSysLogHandler__connect_unixsocket_wrong2 : Refuted (connectUnix_only hW) (connectUnix (lose "OSError" hW)) :=
  bad (connectUnix_only hW), (ob 3, ob 4), { tape := [ok (ob 2), ok (ob 0), ok (ob 3), { raise := some (errV "OSError" 2) }, ok (ob 4), ok (ob 2), { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `SysLogHandler._connect_unixsocket`: without `_.connect(_)`, as if it gave None, no or 0 -/
theorem lhSysLogHandler__connect_unixsocket_wrong3 : Refuted (connectUnix_only hW) (connectUnix (skip "_.connect(_)" hW)) :=
  bad (connectUnix_only hW), (ob 5, ob 3), { tape := [ok (ob 1), ok (ob 2), ok (ob 1), ok (ob 4), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `SysLogHandler._connect_unixsocket`: `socket` is not set -/
theorem lhSysLogHandler__connect_unixsocket_wrong4 : Refuted (connectUnix_only hW) (connectUnix (skip "socket" hW)) :=
  bad (connectUnix_only hW), (ob 0, ob 0), { tape := [{}, ok (ob 1), { raise := some (errV "ValueError" 2) }] }

/-- `SysLogHandler.createSocket`: the opposite of what `_ == _` says -/
theorem lhSysLogHandler_createSocket_wrong1 : Refuted (sysCreate_only hW fuel) (sysCreate (deny "_ == _" hW) fuel) :=
  bad (sysCreate_only hW fuel), (ob 3), { tape := [ok (tupV [(ob 2), (ob 2)]), {}, no, ok (ob 4), ok (ob 1), yes, ok (ob 4), { stop := false, o := tupV [(ob 5), (ob 2), (ob 5), (ob 2), (ob 0)] }, ok (ob 3), {}, no, ok (ob 5), ok (ob 2)] }

/-- `SysLogHandler.createSocket`: None is not known as None -/
theorem lhSysLogHandler_createSocket_wrong2 : Refuted (sysCreate_only hW fuel) (sysCreate (noNone hW) fuel) :=
  bad (sysCreate_only hW fuel), (ob 5), { tape := [ok (tupV [(ob 3), (ob 3)]), {}, no, ok (ob 5), { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `SysLogHandler.createSocket`: without `_.settimeout(_)`, as if it gave None, no or 0 -/
theorem lhSysLogHandler_createSocket_wrong3 : Refuted (sysCreate_only hW fuel) (sysCreate (skip "_.settimeout(_)" hW) fuel) :=
  bad (sysCreate_only hW fuel), (ob 4), { tape := [ok (tupV [(ob 4), (ob 4)]), ok (ob 0), no, ok (ob 2), ok (ob 5), yes, ok (ob 0), { stop := false, o := tupV [(ob 0), (ob 5), (ob 1), (ob 1), (ob 4)] }, ok (ob 2), ok (ob 1), yes, {}, ok (ob 3), no, ok (ob 1), ok (ob 4)] }

/-- `SysLogHandler.createSocket`: `socket` is not set -/
theorem lhSysLogHandler_createSocket_wrong4 : Refuted (sysCreate_only hW fuel) (sysCreate (skip "socket" hW) fuel) :=
  bad (sysCreate_only hW fuel), (ob 3), { tape := [ok (tupV [(ob 2), (ob 2)]), {}, no, ok (ob 4), ok (ob 1), yes, ok (ob 4), { stop := false, o := tupV [(ob 5), (ob 2), (ob 5), (ob 2), (ob 0)] }, ok (ob 3), {}, no, ok (ob 5), ok (ob 2)] }

/-- `SysLogHandler.encodePriority`: `_ + _` in place of `_ | _` -/
theorem lhSysLogHandler_encodePriority_wrong1 : Refuted (encodePriority_only hW) (encodePriority (swap "_ | _" "_ + _" hW)) :=
  bad (encodePriority_only hW), (ob 2, ob 0, ob 4), { tape := [no, no, ok (ob 2), ok (ob 4)] }

/-- `SysLogHandler.encodePriority`: without `isinstance(_, str)`, as if it gave None, no or 0 -/
theorem lhSysLogHandler_encodePriority_wrong2 : Refuted (encodePriority_only hW) (encodePriority (skip "isinstance(_, str)" hW)) :=
  bad (encodePriority_only hW), (ob 3, ob 4, ob 5), { tape := [{ raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `SysLogHandler.encodePriority`: the attribute `priority_names` has another name -/
theorem lhSysLogHandler_encodePriority_wrong3 : Refuted (encodePriority_only hW) (encodePriority (swap "priority_names" "other" hW)) :=
  bad (encodePriority_only hW), (ob 4, ob 0, ob 2), { tape := [no, yes, { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `SysLogHandler.encodePriority`: the arguments of `_ << _` the other way round -/
theorem lhSysLogHandler_encodePriority_wrong4 : Refuted (encodePriority_only hW) (encodePriority (turn "_ << _" hW)) :=
  bad (encodePriority_only hW), (ob 3, ob 3, ob 4), { tape := [no, no, { raise := some (errV "ValueError" 2) }] }

/-- `SysLogHandler.close` is not `closeFirst`. -/
theorem lhSysLogHandler_close_wrong1 : Refuted (closeSock_only hW "socket") (closeFirst hW "socket") :=
  bad (closeSock_only hW "socket"), (ob 0), { tape := [ok (ob 0), ok (ob 2), ok (ob 2), yes, { raise := some (errV "KeyboardInterrupt" 2) }, ok (ob 1)] }

/-- `SysLogHandler.close`: each truth is taken for its opposite -/
theorem lhSysLogHandler_close_wrong2 : Refuted (closeSock_only hW "socket") (closeSock (denyAll hW) "socket") :=
  bad (closeSock_only hW "socket"), (ob 1), { tape := [ok (ob 0), ok (ob 4), ok (ob 0), no, ok (ob 1), ok (ob 1)] }

/-- `SysLogHandler.close`: None is not known as None -/
theorem lhSysLogHandler_close_wrong3 : Refuted (closeSock_only hW "socket") (closeSock (noNone hW) "socket") :=
  bad (closeSock_only hW "socket"), (ob 0), { tape := [ok (ob 0), ok (ob 2), ok (ob 2), yes, { raise := some (errV "KeyboardInterrupt" 2) }, ok (ob 1)] }

/-- `SysLogHandler.close`: without `_.__enter__()`, as if it gave None, no or 0 -/
theorem lhSysLogHandler_close_wrong4 : Refuted (closeSock_only hW "socket") (closeSock (skip "_.__enter__()" hW) "socket") :=
  bad (closeSock_only hW "socket"), (ob 4), { tape := [ok (ob 2), { raise := some (errV "OSError" 1) }] }

/-- `SysLogHandler.mapPriority`: without `_.get(_, _)`, as if it gave None, no or 0 -/
theorem lhSysLogHandler_mapPriority_wrong1 : Refuted (mapPriority_only hW) (mapPriority (skip "_.get(_, _)" hW)) :=
  bad (mapPriority_only hW), (ob 1, ob 3), { tape := [ok (ob 2), ok (ob 1)] }

/-- `SysLogHandler.mapPriority`: the text `warningx` in place of `warning` -/
theorem lhSysLogHandler_mapPriority_wrong2 : Refuted (mapPriority_only hW) (mapPriority (text' "warning" "warningx" hW)) :=
  bad (mapPriority_only hW), (ob 1, ob 3), { tape := [ok (ob 2), ok (ob 1)] }

/-- `SysLogHandler.mapPriority`: the attribute `priority_map` has another name -/
theorem lhSysLogHandler_mapPriority_wrong3 : Refuted (mapPriority_only hW) (mapPriority (swap "priority_map" "other" hW)) :=
  bad (mapPriority_only hW), (ob 2, ob 4), { tape := [{ raise := some (errV "ValueError" 2) }] }

/-- `SysLogHandler.mapPriority`: the arguments of `_.get(_, _)` the other way round -/
theorem lhSysLogHandler_mapPriority_wrong4 : Refuted (mapPriority_only hW) (mapPriority (turn "_.get(_, _)" hW)) :=
  bad (mapPriority_only hW), (ob 1, ob 3), { tape := [ok (ob 2), ok (ob 1)] }

/-- `SysLogHandler.emit`: `_ != _` in place of `_ == _` -/
theorem lhSysLogHandler_emit_wrong1 : Refuted (sysEmit_only hW) (sysEmit (swap "_ == _" "_ != _" hW)) :=
  bad (sysEmit_only hW), (ob 0, ob 4), { tape := [ok (ob 0), ok (ob 2), no, ok (ob 2), no, ok (ob 5), ok (ob 4), ok (ob 0), ok (ob 2), ok (ob 2), ok (ob 3), ok (ob 1), ok (ob 2), ok (ob 5), yes, ok (ob 4), no, ok (ob 0), no, ok (ob 5), ok (ob 4)] }

/-- `SysLogHandler.emit`: no `except Exception` -/
theorem lhSysLogHandler_emit_wrong2 : Refuted (sysEmit_only hW) (sysEmit (lose "Exception" hW)) :=
  bad (sysEmit_only hW), (ob 2, ob 0), { tape := [{ raise := some (errV "OSError" 0) }, ok (ob 0)] }

/-- `SysLogHandler.emit`: without `_.mapPriority(_)`, as if it gave None, no or 0 -/
theorem lhSysLogHandler_emit_wrong3 : Refuted (sysEmit_only hW) (sysEmit (skip "_.mapPriority(_)" hW)) :=
  bad (sysEmit_only hW), (ob 0, ob 5), { tape := [ok (ob 1), ok (ob 0), no, ok (ob 4), no, ok (ob 4), ok (ob 2), { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `SysLogHandler.emit`: the text `utf-8x` in place of `utf-8` -/
theorem lhSysLogHandler_emit_wrong4 : Refuted (sysEmit_only hW) (sysEmit (text' "utf-8" "utf-8x" hW)) :=
  bad (sysEmit_only hW), (ob 1, ob 0), { tape := [ok (ob 1), ok (ob 4), no, ok (ob 1), no, ok (ob 4), ok (ob 5), ok (ob 1), ok (ob 3), ok (ob 5), { raise := some (errV "ValueError" 2) }, ok (ob 0)] }
end PyLean.TextLibs.Lh
