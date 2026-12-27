import PyLean.CoreLibs.SockServMod.Base

/-! Lib/socketserver.py:200-551, CPython 3.15.2: `BaseServer`, `TCPServer` and `UDPServer`, over the world of steps -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SockServMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV onAll)
open PyLean.TextLibs.Op (over Over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- Lib/socketserver.py:200-205 -/
def baseInit : O × O × O → M U O Unit := fun (self, address, handler) => do
  W.setattr "server_address" self address
  W.setattr "RequestHandlerClass" self handler
  let e ← W.call "threading.Event()" []
  W.setattr "__is_shut_down" self e
  W.setattr "__shutdown_request" self (W.bool false)
  return ()
/-- Lib/socketserver.py:207-213 -/
def baseActivate : O → M U O O := fun self => do
  return W.none
/-- As long as `__shutdown_request` is false: `select(poll_interval)`; if `__shutdown_request` is true then, the loop ends, and what is ready is not looked at. If something is ready, `_handle_request_noblock()`; then `service_actions()`. -/
def serveLoop (n : Nat) (self : O) (selector : O) (interval : O) : M U O Unit := do
  let r ← whileX W (fun u => do
    let b ← W.attr "__shutdown_request" self
    let b ← W.truth b
    if b = true then do
      return .inr ()
    else do
      let y ← W.call "_.select(_)" [selector, interval]
      let b ← W.attr "__shutdown_request" self
      let b ← W.truth b
      if b = true then do
        return .inr ()
      else do
        let b ← W.truth y
        let v ← (do
          if b = false then do
            return ()
          else do
            do_ W "_._handle_request_noblock()" [self]
            return ())
        do_ W "_.service_actions()" [self]
        return .inl ()) n ()
  return r
/-- `__shutdown_request` is False, and then `__is_shut_down` is set. -/
def serveEnd (self : O) : M U O Unit := do
  W.setattr "__shutdown_request" self (W.bool false)
  let e ← W.attr "__is_shut_down" self
  do_ W "_.set()" [e]
  return ()
/-- Lib/socketserver.py:215-242 -/
def serveForever (n : Nat) : O × Option O → M U O Unit := fun (self, interval') => do
  let interval := interval'.getD (W.glob "0.5")
  let e ← W.attr "__is_shut_down" self
  do_ W "_.clear()" [e]
  finallyX (do
    let p ← W.call "_ServerSelector()" []
    let r ← withE W p fun selector => do
      do_ W "_.register(_, _)" [selector, self, (W.glob "selectors.EVENT_READ")]
      serveLoop W n self selector interval
    return ()) (do
    serveEnd W self)
/-- Lib/socketserver.py:244-252 -/
def shutdownIt : O → M U O Unit := fun self => do
  W.setattr "__shutdown_request" self (W.bool true)
  let e ← W.attr "__is_shut_down" self
  do_ W "_.wait()" [e]
  return ()
/-- Lib/socketserver.py:254-260 -/
def baseActions : O → M U O O := fun self => do
  return W.none
/-- `self.socket.gettimeout()`; if that is None, `self.timeout`; else, if `self.timeout` is not None, the smaller of the two -/
def leastTime (self : O) : M U O O := do
  let f ← W.attr "socket" self
  let t ← W.call "_.gettimeout()" [f]
  if W.isNone t = true then do
    W.attr "timeout" self
  else do
    let v ← W.attr "timeout" self
    if W.isNone v = true then do
      return t
    else do
      let v ← W.attr "timeout" self
      W.call "min(_, _)" [t, v]
/-- None for None, else the clock and the time -/
def timeEnd (t : O) : M U O O := do
  if W.isNone t = true then do
    return W.none
  else do
    let c ← W.call "time()" []
    W.call "_ + _" [c, t]
/-- `select(timeout)`, again and again: if it is true, what `_handle_request_noblock()` gives; else, if there is a timeout, it becomes the rest until the end time, and if that is less than 0, what `handle_timeout()` gives. -/
def waitOne (n : Nat) (self : O) (selector : O) (t : O) (deadline : O) : M U O O := do
  let r ← whileX W (fun t => do
    let y ← W.call "_.select(_)" [selector, t]
    let b ← W.truth y
    if b = true then do
      let v ← W.call "_._handle_request_noblock()" [self]
      return .inr v
    else do
      if W.isNone t = true then do
        return .inl t
      else do
        let c ← W.call "time()" []
        let t ← W.call "_ - _" [deadline, c]
        let b ← W.test "_ < _" [t, (W.int 0)]
        if b = false then do
          return .inl t
        else do
          let v ← W.call "_.handle_timeout()" [self]
          return .inr v) n t
  return r
/-- Lib/socketserver.py:273-300 -/
def handleRequest (n : Nat) : O → M U O O := fun self => do
  let t ← leastTime W self
  let deadline ← timeEnd W t
  let p ← W.call "_ServerSelector()" []
  let r ← withE W p fun selector => do
    do_ W "_.register(_, _)" [selector, self, (W.glob "selectors.EVENT_READ")]
    waitOne W n self selector t deadline
  return r
/-- `process_request`; after an Exception `handle_error` and then `shutdown_request`, and it does not go on; after any other exception `shutdown_request`, and it goes on. -/
def handleBoth (self : O) (request : O) (client : O) : M U O O := do
  tryX (do
    do_ W "_.process_request(_, _)" [self, request, client]
    return W.none) (onOr W "Exception" (fun e => do
    do_ W "_.handle_error(_, _)" [self, request, client]
    do_ W "_.shutdown_request(_)" [self, request]
    return W.none) fun e => do
    do_ W "_.shutdown_request(_)" [self, request]
    raise e)
/-- Lib/socketserver.py:302-323 -/
def handleNoblock : O → M U O O := fun self => do
  let r ← (tryX (do
    let x ← W.call "_.get_request()" [self]
    let p ← W.pair x
    return (true, p)) (on W "OSError" fun e => do
    return (false, (W.none, W.none))))
  if r.1 = false then do
    return W.none
  else do
    let y ← W.call "_.verify_request(_, _)" [self, r.2.1, r.2.2]
    let b ← W.truth y
    if b = true then do
      handleBoth W self r.2.1 r.2.2
    else do
      do_ W "_.shutdown_request(_)" [self, r.2.1]
      return W.none
/-- Lib/socketserver.py:325-330 -/
def baseTimeout : O → M U O O := fun self => do
  return W.none
/-- Lib/socketserver.py:332-338 -/
def baseVerify : O × O × O → M U O O := fun (self, request, client) => do
  return (W.bool true)
/-- Lib/socketserver.py:340-347 -/
def baseProcess : O × O × O → M U O Unit := fun (self, request, client) => do
  do_ W "_.finish_request(_, _)" [self, request, client]
  do_ W "_.shutdown_request(_)" [self, request]
  return ()
/-- Lib/socketserver.py:349-355 -/
def baseServerClose : O → M U O O := fun self => do
  return W.none
/-- Lib/socketserver.py:357-359 -/
def baseFinish : O × O × O → M U O Unit := fun (self, request, client) => do
  do_ W "_.RequestHandlerClass(_, _, _)" [self, request, client, self]
  return ()
/-- Lib/socketserver.py:361-363 -/
def baseShutdownRequest : O × O → M U O Unit := fun (self, request) => do
  do_ W "_.close_request(_)" [self, request]
  return ()
/-- Lib/socketserver.py:365-367 -/
def baseCloseRequest : O × O → M U O O := fun (self, request) => do
  return W.none
/-- Lib/socketserver.py:369-380 -/
def baseError : O × O × O → M U O Unit := fun (self, request, client) => do
  let l := (W.str (List.replicate 40 45))
  do_ W "print(_, file=_)" [l, (W.glob "sys.stderr")]
  do_ W "print(_, _, file=_)" [(W.s "Exception occurred during processing of request from"), client, (W.glob "sys.stderr")]
  let m ← W.call "import traceback" []
  do_ W "_.print_exc()" [m]
  do_ W "print(_, file=_)" [l, (W.glob "sys.stderr")]
  return ()
/-- Lib/socketserver.py:382-383 -/
def baseEnter : O → M U O O := fun self => do
  let _ := W
  return self
/-- Lib/socketserver.py:385-386 -/
def baseExit : O × O → M U O O := fun (self, args) => do
  do_ W "_.server_close()" [self]
  return W.none
/-- Lib/socketserver.py:447-458 -/
def tcpInit : O × O × O × Option O → M U O Unit := fun (self, address, handler, activate') => do
  let activate := activate'.getD (W.bool true)
  do_ W "BaseServer.__init__(_, _, _)" [self, address, handler]
  let f ← W.attr "address_family" self
  let t ← W.attr "socket_type" self
  let c ← W.call "socket.socket(_, _)" [f, t]
  W.setattr "socket" self c
  let b ← W.truth activate
  if b = false then do
    return ()
  else do
    tryX (do
      do_ W "_.server_bind()" [self]
      do_ W "_.server_activate()" [self]
      return ()) (onAll fun e => do
      do_ W "_.server_close()" [self]
      raise e)
/-- Is `allow_reuse_port` true, has `socket` a SO_REUSEPORT, and is `address_family` equal to AF_INET or to AF_INET6? -/
def reusePort (self : O) : M U O Bool := do
  let v ← W.attr "allow_reuse_port" self
  let b ← W.truth v
  if b = false then do
    return false
  else do
    let b ← W.test "hasattr(_, 'SO_REUSEPORT')" [(W.glob "socket")]
    if b = false then do
      return false
    else do
      let f ← W.attr "address_family" self
      let b ← W.test "_ == _" [f, (W.glob "socket.AF_INET")]
      if b = true then do
        return true
      else do
        W.test "_ == _" [f, (W.glob "socket.AF_INET6")]
/-- Is `allow_reuse_address` true, and has `socket` a SO_REUSEADDR? -/
def reuseAddress (self : O) : M U O Bool := do
  let v ← W.attr "allow_reuse_address" self
  let b ← W.truth v
  if b = false then do
    return false
  else do
    W.test "hasattr(_, 'SO_REUSEADDR')" [(W.glob "socket")]
/-- Lib/socketserver.py:460-476 -/
def tcpBind : O → M U O Unit := fun self => do
  let b ← reuseAddress W self
  let u ← (do
    if b = false then do
      return ()
    else do
      let c ← W.attr "socket" self
      do_ W "_.setsockopt(_, _, _)" [c, (W.glob "socket.SOL_SOCKET"), (W.glob "socket.SO_REUSEADDR"), (W.int 1)]
      return ())
  let b ← reusePort W self
  let u ← (do
    if b = false then do
      return ()
    else do
      let c ← W.attr "socket" self
      do_ W "_.setsockopt(_, _, _)" [c, (W.glob "socket.SOL_SOCKET"), (W.glob "socket.SO_REUSEPORT"), (W.int 1)]
      return ())
  let c ← W.attr "socket" self
  let a ← W.attr "server_address" self
  do_ W "_.bind(_)" [c, a]
  let c ← W.attr "socket" self
  let a ← W.call "_.getsockname()" [c]
  W.setattr "server_address" self a
  return ()
/-- Lib/socketserver.py:478-484 -/
def tcpActivate : O → M U O Unit := fun self => do
  let c ← W.attr "socket" self
  let n1 ← W.attr "request_queue_size" self
  do_ W "_.listen(_)" [c, n1]
  return ()
/-- Lib/socketserver.py:486-492 -/
def tcpServerClose : O → M U O Unit := fun self => do
  let c ← W.attr "socket" self
  do_ W "_.close()" [c]
  return ()
/-- Lib/socketserver.py:494-500 -/
def tcpFileno : O → M U O O := fun self => do
  let c ← W.attr "socket" self
  W.call "_.fileno()" [c]
/-- Lib/socketserver.py:502-508 -/
def tcpGetRequest : O → M U O O := fun self => do
  let c ← W.attr "socket" self
  W.call "_.accept()" [c]
/-- Lib/socketserver.py:510-518 -/
def tcpShutdownRequest : O × O → M U O Unit := fun (self, request) => do
  let u ← (tryX (do
    do_ W "_.shutdown(_)" [request, (W.glob "socket.SHUT_WR")]
    return ()) (on W "OSError" fun e => do
    return ()))
  do_ W "_.close_request(_)" [self, request]
  return ()
/-- Lib/socketserver.py:520-522 -/
def tcpCloseRequest : O × O → M U O Unit := fun (self, request) => do
  do_ W "_.close()" [request]
  return ()
/-- Lib/socketserver.py:537-539 -/
def udpGetRequest : O → M U O O := fun self => do
  let c ← W.attr "socket" self
  let m ← W.attr "max_packet_size" self
  let x ← W.call "_.recvfrom(_)" [c, m]
  let p ← W.pair x
  let c ← W.attr "socket" self
  return (W.tup [W.tup [p.1, c], p.2])
/-- Lib/socketserver.py:541-543 -/
def udpActivate : O → M U O O := fun self => do
  return W.none
/-- Lib/socketserver.py:545-547 -/
def udpShutdownRequest : O × O → M U O Unit := fun (self, request) => do
  do_ W "_.close_request(_)" [self, request]
  return ()
/-- Lib/socketserver.py:549-551 -/
def udpCloseRequest : O × O → M U O O := fun (self, request) => do
  return W.none
end
end PyLean.CoreLibs.SockServMod
