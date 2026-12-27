import PyLean.CoreLibs.SockServMod.Servers

/-! Functions that one could write in place of those of Servers.lean, each with one mistake of meaning. They are refuted in ServersWrong.lean. -/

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

/-- starts with a request to shut down, so that `serve_forever` ends at once -/
def baseInit_w1 : O × O × O → M U O Unit := fun (self, address, handler) => do
  W.setattr "server_address" self address
  W.setattr "RequestHandlerClass" self handler
  let e ← W.call "threading.Event()" []
  W.setattr "__is_shut_down" self e
  W.setattr "__shutdown_request" self (W.bool true)
  return ()
/-- exchanges the address and the class -/
def baseInit_w2 : O × O × O → M U O Unit := fun (self, address, handler) => do
  W.setattr "server_address" self handler
  W.setattr "RequestHandlerClass" self address
  let e ← W.call "threading.Event()" []
  W.setattr "__is_shut_down" self e
  W.setattr "__shutdown_request" self (W.bool false)
  return ()
/-- gives the server -/
def baseActivate_w1 : O → M U O O := fun self => do
  let _ := W
  return self
/-- its part `serveLoop` -/
def serveForever_w1_serveLoop (n : Nat) (self : O) (selector : O) (interval : O) : M U O Unit := do
  let r ← whileX W (fun u => do
    let b ← W.attr "__shutdown_request" self
    let b ← W.truth b
    if b = true then do
      return .inr ()
    else do
      let y ← W.call "_.select(_)" [selector, interval]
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
/-- handles a request that is ready after a shutdown too -/
def serveForever_w1 (n : Nat) : O × Option O → M U O Unit := fun (self, interval') => do
  let interval := interval'.getD (W.glob "0.5")
  let e ← W.attr "__is_shut_down" self
  do_ W "_.clear()" [e]
  finallyX (do
    let p ← W.call "_ServerSelector()" []
    let r ← withE W p fun selector => do
      do_ W "_.register(_, _)" [selector, self, (W.glob "selectors.EVENT_READ")]
      serveForever_w1_serveLoop W n self selector interval
    return ()) (do
    serveEnd W self)
/-- its part `serveEnd` -/
def serveForever_w2_serveEnd (self : O) : M U O Unit := do
  let e ← W.attr "__is_shut_down" self
  do_ W "_.set()" [e]
  return ()
/-- does not reset the request to shut down, so that the next call ends at once -/
def serveForever_w2 (n : Nat) : O × Option O → M U O Unit := fun (self, interval') => do
  let interval := interval'.getD (W.glob "0.5")
  let e ← W.attr "__is_shut_down" self
  do_ W "_.clear()" [e]
  finallyX (do
    let p ← W.call "_ServerSelector()" []
    let r ← withE W p fun selector => do
      do_ W "_.register(_, _)" [selector, self, (W.glob "selectors.EVENT_READ")]
      serveLoop W n self selector interval
    return ()) (do
    serveForever_w2_serveEnd W self)
/-- its part `serveEnd` -/
def serveForever_w3_serveEnd (self : O) : M U O Unit := do
  W.setattr "__shutdown_request" self (W.bool false)
  let e ← W.attr "__is_shut_down" self
  return ()
/-- does not tell `shutdown` that it has ended -/
def serveForever_w3 (n : Nat) : O × Option O → M U O Unit := fun (self, interval') => do
  let interval := interval'.getD (W.glob "0.5")
  let e ← W.attr "__is_shut_down" self
  do_ W "_.clear()" [e]
  finallyX (do
    let p ← W.call "_ServerSelector()" []
    let r ← withE W p fun selector => do
      do_ W "_.register(_, _)" [selector, self, (W.glob "selectors.EVENT_READ")]
      serveLoop W n self selector interval
    return ()) (do
    serveForever_w3_serveEnd W self)
/-- its part `serveLoop` -/
def serveForever_w4_serveLoop (n : Nat) (self : O) (selector : O) (interval : O) : M U O Unit := do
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
          if b = true then do
            return ()
          else do
            do_ W "_._handle_request_noblock()" [self]
            return ())
        do_ W "_.service_actions()" [self]
        return .inl ()) n ()
  return r
/-- handles requests only when nothing is ready -/
def serveForever_w4 (n : Nat) : O × Option O → M U O Unit := fun (self, interval') => do
  let interval := interval'.getD (W.glob "0.5")
  let e ← W.attr "__is_shut_down" self
  do_ W "_.clear()" [e]
  finallyX (do
    let p ← W.call "_ServerSelector()" []
    let r ← withE W p fun selector => do
      do_ W "_.register(_, _)" [selector, self, (W.glob "selectors.EVENT_READ")]
      serveForever_w4_serveLoop W n self selector interval
    return ()) (do
    serveEnd W self)
/-- waits before it asks for the end -/
def shutdownIt_w1 : O → M U O Unit := fun self => do
  let e ← W.attr "__is_shut_down" self
  do_ W "_.wait()" [e]
  W.setattr "__shutdown_request" self (W.bool true)
  return ()
/-- does not wait -/
def shutdownIt_w2 : O → M U O Unit := fun self => do
  W.setattr "__shutdown_request" self (W.bool true)
  let e ← W.attr "__is_shut_down" self
  return ()
/-- gives the server -/
def baseActions_w1 : O → M U O O := fun self => do
  let _ := W
  return self
/-- its part `waitOne` -/
def handleRequest_w1_waitOne (n : Nat) (self : O) (selector : O) (t : O) (deadline : O) : M U O O := do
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
        let v ← W.call "_.handle_timeout()" [self]
        return .inr v) n t
  return r
/-- gives up after the first `select` that gives nothing, also if it was too early -/
def handleRequest_w1 (n : Nat) : O → M U O O := fun self => do
  let t ← leastTime W self
  let deadline ← timeEnd W t
  let p ← W.call "_ServerSelector()" []
  let r ← withE W p fun selector => do
    do_ W "_.register(_, _)" [selector, self, (W.glob "selectors.EVENT_READ")]
    handleRequest_w1_waitOne W n self selector t deadline
  return r
/-- its part `leastTime` -/
def handleRequest_w2_leastTime (self : O) : M U O O := do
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
      W.call "max(_, _)" [t, v]
/-- waits for the longer of the two times -/
def handleRequest_w2 (n : Nat) : O → M U O O := fun self => do
  let t ← handleRequest_w2_leastTime W self
  let deadline ← timeEnd W t
  let p ← W.call "_ServerSelector()" []
  let r ← withE W p fun selector => do
    do_ W "_.register(_, _)" [selector, self, (W.glob "selectors.EVENT_READ")]
    waitOne W n self selector t deadline
  return r
/-- its part `leastTime` -/
def handleRequest_w3_leastTime (self : O) : M U O O := do
  let f ← W.attr "socket" self
  let t ← W.call "_.gettimeout()" [f]
  W.attr "timeout" self
/-- does not look at the timeout of the socket -/
def handleRequest_w3 (n : Nat) : O → M U O O := fun self => do
  let t ← handleRequest_w3_leastTime W self
  let deadline ← timeEnd W t
  let p ← W.call "_ServerSelector()" []
  let r ← withE W p fun selector => do
    do_ W "_.register(_, _)" [selector, self, (W.glob "selectors.EVENT_READ")]
    waitOne W n self selector t deadline
  return r
/-- its part `handleBoth` -/
def handleNoblock_w1_handleBoth (self : O) (request : O) (client : O) : M U O O := do
  tryX (do
    do_ W "_.process_request(_, _)" [self, request, client]
    return W.none) (onOr W "Exception" (fun e => do
    do_ W "_.handle_error(_, _)" [self, request, client]
    return W.none) fun e => do
    do_ W "_.shutdown_request(_)" [self, request]
    raise e)
/-- leaves the request open after an error -/
def handleNoblock_w1 : O → M U O O := fun self => do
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
      handleNoblock_w1_handleBoth W self r.2.1 r.2.2
    else do
      do_ W "_.shutdown_request(_)" [self, r.2.1]
      return W.none
/-- leaves a request open that is refused -/
def handleNoblock_w2 : O → M U O O := fun self => do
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
      return W.none
/-- its part `handleBoth` -/
def handleNoblock_w3_handleBoth (self : O) (request : O) (client : O) : M U O O := do
  tryX (do
    do_ W "_.process_request(_, _)" [self, request, client]
    return W.none) (onOr W "Exception" (fun e => do
    do_ W "_.handle_error(_, _)" [self, request, client]
    do_ W "_.shutdown_request(_)" [self, request]
    return W.none) fun e => do
    do_ W "_.shutdown_request(_)" [self, request]
    return W.none)
/-- goes on after a KeyboardInterrupt -/
def handleNoblock_w3 : O → M U O O := fun self => do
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
      handleNoblock_w3_handleBoth W self r.2.1 r.2.2
    else do
      do_ W "_.shutdown_request(_)" [self, r.2.1]
      return W.none
/-- does not ask `verify_request` -/
def handleNoblock_w4 : O → M U O O := fun self => do
  let r ← (tryX (do
    let x ← W.call "_.get_request()" [self]
    let p ← W.pair x
    return (true, p)) (on W "OSError" fun e => do
    return (false, (W.none, W.none))))
  if r.1 = false then do
    return W.none
  else do
    let y ← W.call "_.verify_request(_, _)" [self, r.2.1, r.2.2]
    let b := true
    if b = true then do
      handleBoth W self r.2.1 r.2.2
    else do
      do_ W "_.shutdown_request(_)" [self, r.2.1]
      return W.none
/-- gives the server -/
def baseTimeout_w1 : O → M U O O := fun self => do
  let _ := W
  return self
/-- refuses each request -/
def baseVerify_w1 : O × O × O → M U O O := fun (self, request, client) => do
  return (W.bool false)
/-- closes the request before it is handled -/
def baseProcess_w1 : O × O × O → M U O Unit := fun (self, request, client) => do
  do_ W "_.shutdown_request(_)" [self, request]
  do_ W "_.finish_request(_, _)" [self, request, client]
  return ()
/-- does not close the request -/
def baseProcess_w2 : O × O × O → M U O Unit := fun (self, request, client) => do
  do_ W "_.finish_request(_, _)" [self, request, client]
  return ()
/-- gives the server -/
def baseServerClose_w1 : O → M U O O := fun self => do
  let _ := W
  return self
/-- exchanges the request and the address -/
def baseFinish_w1 : O × O × O → M U O Unit := fun (self, request, client) => do
  do_ W "_.RequestHandlerClass(_, _, _)" [self, client, request, self]
  return ()
/-- does not make a handler -/
def baseFinish_w2 : O × O × O → M U O Unit := fun (self, request, client) => do
  let _ := W
  return ()
/-- calls itself -/
def baseShutdownRequest_w1 : O × O → M U O Unit := fun (self, request) => do
  do_ W "_.shutdown_request(_)" [self, request]
  return ()
/-- closes the server -/
def baseShutdownRequest_w2 : O × O → M U O Unit := fun (self, request) => do
  do_ W "_.server_close()" [self]
  return ()
/-- gives the request -/
def baseCloseRequest_w1 : O × O → M U O O := fun (self, request) => do
  let _ := W
  return request
/-- names the request in place of the address -/
def baseError_w1 : O × O × O → M U O Unit := fun (self, request, client) => do
  let l := (W.str (List.replicate 40 45))
  do_ W "print(_, file=_)" [l, (W.glob "sys.stderr")]
  do_ W "print(_, _, file=_)" [(W.s "Exception occurred during processing of request from"), request, (W.glob "sys.stderr")]
  let m ← W.call "import traceback" []
  do_ W "_.print_exc()" [m]
  do_ W "print(_, file=_)" [l, (W.glob "sys.stderr")]
  return ()
/-- prints no traceback -/
def baseError_w2 : O × O × O → M U O Unit := fun (self, request, client) => do
  let l := (W.str (List.replicate 40 45))
  do_ W "print(_, file=_)" [l, (W.glob "sys.stderr")]
  do_ W "print(_, _, file=_)" [(W.s "Exception occurred during processing of request from"), client, (W.glob "sys.stderr")]
  let m ← W.call "import traceback" []
  do_ W "print(_, file=_)" [l, (W.glob "sys.stderr")]
  return ()
/-- prints to the standard output -/
def baseError_w3 : O × O × O → M U O Unit := fun (self, request, client) => do
  let l := (W.str (List.replicate 40 45))
  do_ W "print(_, file=_)" [l, (W.glob "sys.stdout")]
  do_ W "print(_, _, file=_)" [(W.s "Exception occurred during processing of request from"), client, (W.glob "sys.stdout")]
  let m ← W.call "import traceback" []
  do_ W "_.print_exc()" [m]
  do_ W "print(_, file=_)" [l, (W.glob "sys.stdout")]
  return ()
/-- gives None -/
def baseEnter_w1 : O → M U O O := fun self => do
  return W.none
/-- gives what `server_close` gives -/
def baseExit_w1 : O × O → M U O O := fun (self, args) => do
  W.call "_.server_close()" [self]
/-- asks the loop to end in place of closing -/
def baseExit_w2 : O × O → M U O O := fun (self, args) => do
  do_ W "_.shutdown()" [self]
  return W.none
/-- leaves the socket open after an error -/
def tcpInit_w1 : O × O × O × Option O → M U O Unit := fun (self, address, handler, activate') => do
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
      raise e)
/-- closes only after an OSError -/
def tcpInit_w2 : O × O × O × Option O → M U O Unit := fun (self, address, handler, activate') => do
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
      return ()) (on W "OSError" fun e => do
      do_ W "_.server_close()" [self]
      raise e)
/-- listens before it has an address -/
def tcpInit_w3 : O × O × O × Option O → M U O Unit := fun (self, address, handler, activate') => do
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
      do_ W "_.server_activate()" [self]
      do_ W "_.server_bind()" [self]
      return ()) (onAll fun e => do
      do_ W "_.server_close()" [self]
      raise e)
/-- keeps the address that was given, as with the port 0 -/
def tcpBind_w1 : O → M U O Unit := fun self => do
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
  return ()
/-- its part `reusePort` -/
def tcpBind_w2_reusePort (self : O) : M U O Bool := do
  let v ← W.attr "allow_reuse_port" self
  let b ← W.truth v
  if b = false then do
    return false
  else do
    let b ← W.test "hasattr(_, 'SO_REUSEPORT')" [(W.glob "socket")]
    if b = false then do
      return false
    else do
      return true
/-- reuses the port for each family, which Linux refuses for AF_UNIX -/
def tcpBind_w2 : O → M U O Unit := fun self => do
  let b ← reuseAddress W self
  let u ← (do
    if b = false then do
      return ()
    else do
      let c ← W.attr "socket" self
      do_ W "_.setsockopt(_, _, _)" [c, (W.glob "socket.SOL_SOCKET"), (W.glob "socket.SO_REUSEADDR"), (W.int 1)]
      return ())
  let b ← tcpBind_w2_reusePort W self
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
/-- its part `reusePort` -/
def tcpBind_w3_reusePort (self : O) : M U O Bool := do
  let v ← W.attr "allow_reuse_address" self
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
/-- reuses the port when only the address may be reused -/
def tcpBind_w3 : O → M U O Unit := fun self => do
  let b ← reuseAddress W self
  let u ← (do
    if b = false then do
      return ()
    else do
      let c ← W.attr "socket" self
      do_ W "_.setsockopt(_, _, _)" [c, (W.glob "socket.SOL_SOCKET"), (W.glob "socket.SO_REUSEADDR"), (W.int 1)]
      return ())
  let b ← tcpBind_w3_reusePort W self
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
/-- listens without the size of the queue -/
def tcpActivate_w1 : O → M U O Unit := fun self => do
  let c ← W.attr "socket" self
  let n1 ← W.attr "request_queue_size" self
  do_ W "_.listen()" [c]
  return ()
/-- does nothing, as UDPServer does -/
def tcpActivate_w2 : O → M U O Unit := fun self => do
  let _ := W
  let c := self
  return ()
/-- shuts the socket down only -/
def tcpServerClose_w1 : O → M U O Unit := fun self => do
  let c ← W.attr "socket" self
  do_ W "_.shutdown(_)" [c, (W.glob "socket.SHUT_WR")]
  return ()
/-- calls itself -/
def tcpServerClose_w2 : O → M U O Unit := fun self => do
  do_ W "_.server_close()" [self]
  return ()
/-- gives the socket itself -/
def tcpFileno_w1 : O → M U O O := fun self => do
  let c ← W.attr "socket" self
  return c
/-- asks itself -/
def tcpFileno_w2 : O → M U O O := fun self => do
  let c ← W.attr "socket" self
  W.call "_.fileno()" [self]
/-- asks itself -/
def tcpGetRequest_w1 : O → M U O O := fun self => do
  let c ← W.attr "socket" self
  W.call "_.accept()" [self]
/-- gives the socket of the server -/
def tcpGetRequest_w2 : O → M U O O := fun self => do
  let c ← W.attr "socket" self
  let v ← W.call "_.accept()" [c]
  return c
/-- lets an OSError go on, so that a request that the client has closed stays open -/
def tcpShutdownRequest_w1 : O × O → M U O Unit := fun (self, request) => do
  let u ← (tryX (do
    do_ W "_.shutdown(_)" [request, (W.glob "socket.SHUT_WR")]
    return ()) (on W "InterruptedError" fun e => do
    return ()))
  do_ W "_.close_request(_)" [self, request]
  return ()
/-- closes without `shutdown`, so that a copy in a child keeps the connection open -/
def tcpShutdownRequest_w2 : O × O → M U O Unit := fun (self, request) => do
  let u ← (tryX (do
    return ()) (on W "OSError" fun e => do
    return ()))
  do_ W "_.close_request(_)" [self, request]
  return ()
/-- shuts the other direction down -/
def tcpShutdownRequest_w3 : O × O → M U O Unit := fun (self, request) => do
  let u ← (tryX (do
    do_ W "_.shutdown(_)" [request, (W.glob "socket.SHUT_RD")]
    return ()) (on W "OSError" fun e => do
    return ()))
  do_ W "_.close_request(_)" [self, request]
  return ()
/-- closes the server -/
def tcpCloseRequest_w1 : O × O → M U O Unit := fun (self, request) => do
  do_ W "_.close()" [self]
  return ()
/-- does nothing -/
def tcpCloseRequest_w2 : O × O → M U O Unit := fun (self, request) => do
  let _ := W
  return ()
/-- gives the data without the socket, so that no answer can be sent -/
def udpGetRequest_w1 : O → M U O O := fun self => do
  let c ← W.attr "socket" self
  let m ← W.attr "max_packet_size" self
  let x ← W.call "_.recvfrom(_)" [c, m]
  let p ← W.pair x
  let c ← W.attr "socket" self
  return (W.tup [p.1, p.2])
/-- exchanges the data and the address -/
def udpGetRequest_w2 : O → M U O O := fun self => do
  let c ← W.attr "socket" self
  let m ← W.attr "max_packet_size" self
  let x ← W.call "_.recvfrom(_)" [c, m]
  let p ← W.pair x
  let c ← W.attr "socket" self
  return (W.tup [W.tup [p.2, c], p.1])
/-- gives the server -/
def udpActivate_w1 : O → M U O O := fun self => do
  let _ := W
  return self
/-- calls itself -/
def udpShutdownRequest_w1 : O × O → M U O Unit := fun (self, request) => do
  do_ W "_.shutdown_request(_)" [self, request]
  return ()
/-- closes the server -/
def udpShutdownRequest_w2 : O × O → M U O Unit := fun (self, request) => do
  do_ W "_.server_close()" [self]
  return ()
/-- gives the request -/
def udpCloseRequest_w1 : O × O → M U O O := fun (self, request) => do
  let _ := W
  return request
end
end PyLean.CoreLibs.SockServMod
