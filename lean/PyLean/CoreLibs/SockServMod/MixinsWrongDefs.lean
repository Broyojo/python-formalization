import PyLean.CoreLibs.SockServMod.Mixins

/-! Functions that one could write in place of those of Mixins.lean, each with one mistake of meaning. They are refuted in MixinsWrong.lean. -/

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

/-- goes over the set itself, which changes on the way -/
def collectChildren_w1 (n : Nat) : O × Option O → M U O Unit := fun (self, blocking') => do
  let blocking := blocking'.getD (W.bool false)
  let a ← W.attr "active_children" self
  if W.isNone a = true then do
    return ()
  else do
    reapMany W n self
    let a ← W.attr "active_children" self
    let l := a
    let u ← over W n l () fun u pid => do
      reapThis W self blocking pid
    return ()
/-- its part `reapThis` -/
def collectChildren_w2_reapThis (self : O) (blocking : O) (pid : O) : M U O Unit := do
  let r ← (tryX (do
    let b ← W.truth blocking
    let f := if b = true then W.int 0 else W.int 0
    let x ← W.call "os.waitpid(_, _)" [pid, f]
    let p ← W.pair x
    return (true, p.1)) (on2 W "ChildProcessError" (fun e => do
    let a ← W.attr "active_children" self
    do_ W "_.discard(_)" [a, pid]
    return (false, W.none)) "OSError" fun e => do
    return (false, W.none)))
  if r.1 = false then do
    return ()
  else do
    dropChild W self r.2
/-- waits for each child, also without `blocking` -/
def collectChildren_w2 (n : Nat) : O × Option O → M U O Unit := fun (self, blocking') => do
  let blocking := blocking'.getD (W.bool false)
  let a ← W.attr "active_children" self
  if W.isNone a = true then do
    return ()
  else do
    reapMany W n self
    let a ← W.attr "active_children" self
    let l ← W.call "_.copy()" [a]
    let u ← over W n l () fun u pid => do
      collectChildren_w2_reapThis W self blocking pid
    return ()
/-- its part `reapThis` -/
def collectChildren_w3_reapThis (self : O) (blocking : O) (pid : O) : M U O Unit := do
  let r ← (tryX (do
    let b ← W.truth blocking
    let f := if b = true then W.int 0 else W.glob "os.WNOHANG"
    let x ← W.call "os.waitpid(_, _)" [pid, f]
    let p ← W.pair x
    return (true, p.1)) (on2 W "ChildProcessError" (fun e => do
    return (false, W.none)) "OSError" fun e => do
    return (false, W.none)))
  if r.1 = false then do
    return ()
  else do
    dropChild W self r.2
/-- keeps a child that another part of the program has waited for -/
def collectChildren_w3 (n : Nat) : O × Option O → M U O Unit := fun (self, blocking') => do
  let blocking := blocking'.getD (W.bool false)
  let a ← W.attr "active_children" self
  if W.isNone a = true then do
    return ()
  else do
    reapMany W n self
    let a ← W.attr "active_children" self
    let l ← W.call "_.copy()" [a]
    let u ← over W n l () fun u pid => do
      collectChildren_w3_reapThis W self blocking pid
    return ()
/-- its part `reapMany` -/
def collectChildren_w4_reapMany (n : Nat) (self : O) : M U O Unit := do
  let r ← whileX W (fun u => do
    let a ← W.attr "active_children" self
    let l ← W.num "len(_)" [a]
    let m ← W.attr "max_children" self
    let b ← W.test "_ > _" [(W.int l), m]
    if b = false then do
      return .inr ()
    else do
      let b ← reapOne W self
      if b = true then do
        return .inl ()
      else do
        return .inr ()) n ()
  return r
/-- lets one child more than the limit run -/
def collectChildren_w4 (n : Nat) : O × Option O → M U O Unit := fun (self, blocking') => do
  let blocking := blocking'.getD (W.bool false)
  let a ← W.attr "active_children" self
  if W.isNone a = true then do
    return ()
  else do
    collectChildren_w4_reapMany W n self
    let a ← W.attr "active_children" self
    let l ← W.call "_.copy()" [a]
    let u ← over W n l () fun u pid => do
      reapThis W self blocking pid
    return ()
/-- waits for all children -/
def forkTimeout_w1 : O → M U O Unit := fun self => do
  do_ W "_.collect_children(blocking=_)" [self, (W.bool true)]
  return ()
/-- does nothing, as BaseServer does -/
def forkTimeout_w2 : O → M U O Unit := fun self => do
  let _ := W
  return ()
/-- waits for all children -/
def forkActions_w1 : O → M U O Unit := fun self => do
  do_ W "_.collect_children(blocking=_)" [self, (W.bool true)]
  return ()
/-- does nothing, as BaseServer does -/
def forkActions_w2 : O → M U O Unit := fun self => do
  let _ := W
  return ()
/-- does not remember the child, which stays a zombie -/
def forkProcess_w1 : O × O × O → M U O Unit := fun (self, request, client) => do
  let pid ← W.call "os.fork()" []
  let b ← W.truth pid
  if b = false then do
    childRun W self request client
  else do
    let a ← W.attr "active_children" self
    let u ← (do
      if W.isNone a = false then do
        return ()
      else do
        let c ← W.call "set()" []
        W.setattr "active_children" self c
        return ())
    let a ← W.attr "active_children" self
    do_ W "_.close_request(_)" [self, request]
    return ()
/-- shuts the connection down in the parent, before the child has answered -/
def forkProcess_w2 : O × O × O → M U O Unit := fun (self, request, client) => do
  let pid ← W.call "os.fork()" []
  let b ← W.truth pid
  if b = false then do
    childRun W self request client
  else do
    let a ← W.attr "active_children" self
    let u ← (do
      if W.isNone a = false then do
        return ()
      else do
        let c ← W.call "set()" []
        W.setattr "active_children" self c
        return ())
    let a ← W.attr "active_children" self
    do_ W "_.add(_)" [a, pid]
    do_ W "_.shutdown_request(_)" [self, request]
    return ()
/-- its part `childRun` -/
def forkProcess_w3_childRun (self : O) (request : O) (client : O) : M U O Unit := do
  let r ← (tryX (do
    tryX (do
      do_ W "_.finish_request(_, _)" [self, request, client]
      return (W.int 0)) (on W "Exception" fun e => do
      do_ W "_.handle_error(_, _)" [self, request, client]
      return (W.int 0))) (onAll fun e => do
    childEnd W self request (W.int 1)
    raise e))
  childEnd W self request r
/-- ends with the status 0 after an error too -/
def forkProcess_w3 : O × O × O → M U O Unit := fun (self, request, client) => do
  let pid ← W.call "os.fork()" []
  let b ← W.truth pid
  if b = false then do
    forkProcess_w3_childRun W self request client
  else do
    let a ← W.attr "active_children" self
    let u ← (do
      if W.isNone a = false then do
        return ()
      else do
        let c ← W.call "set()" []
        W.setattr "active_children" self c
        return ())
    let a ← W.attr "active_children" self
    do_ W "_.add(_)" [a, pid]
    do_ W "_.close_request(_)" [self, request]
    return ()
/-- its part `childEnd` -/
def forkProcess_w4_childEnd (self : O) (request : O) (status : O) : M U O Unit := do
  do_ W "_.shutdown_request(_)" [self, request]
  do_ W "os._exit(_)" [status]
  return ()
/-- its part `childRun` -/
def forkProcess_w4_childRun (self : O) (request : O) (client : O) : M U O Unit := do
  let r ← (tryX (do
    tryX (do
      do_ W "_.finish_request(_, _)" [self, request, client]
      return (W.int 0)) (on W "Exception" fun e => do
      do_ W "_.handle_error(_, _)" [self, request, client]
      return (W.int 1))) (onAll fun e => do
    forkProcess_w4_childEnd W self request (W.int 1)
    raise e))
  forkProcess_w4_childEnd W self request r
/-- goes on as a second server after an error in `shutdown_request` -/
def forkProcess_w4 : O × O × O → M U O Unit := fun (self, request, client) => do
  let pid ← W.call "os.fork()" []
  let b ← W.truth pid
  if b = false then do
    forkProcess_w4_childRun W self request client
  else do
    let a ← W.attr "active_children" self
    let u ← (do
      if W.isNone a = false then do
        return ()
      else do
        let c ← W.call "set()" []
        W.setattr "active_children" self c
        return ())
    let a ← W.attr "active_children" self
    do_ W "_.add(_)" [a, pid]
    do_ W "_.close_request(_)" [self, request]
    return ()
/-- never waits -/
def forkServerClose_w1 : O → M U O Unit := fun self => do
  do_ W "super().server_close()" [self]
  let b ← W.attr "block_on_close" self
  do_ W "_.collect_children()" [self]
  return ()
/-- leaves the socket open -/
def forkServerClose_w2 : O → M U O Unit := fun self => do
  let b ← W.attr "block_on_close" self
  do_ W "_.collect_children(blocking=_)" [self, b]
  return ()
/-- waits before the socket is closed -/
def forkServerClose_w3 : O → M U O Unit := fun self => do
  let b ← W.attr "block_on_close" self
  do_ W "_.collect_children(blocking=_)" [self, b]
  do_ W "super().server_close()" [self]
  return ()
/-- keeps daemon threads too, and `join` would wait for them -/
def threadsAppend_w1 : O × O → M U O Unit := fun (self, thread) => do
  do_ W "_.reap()" [self]
  let d ← W.attr "daemon" thread
  let b ← W.truth d
  do_ W "super().append(_)" [self, thread]
  return ()
/-- never drops threads that have ended -/
def threadsAppend_w2 : O × O → M U O Unit := fun (self, thread) => do
  let d ← W.attr "daemon" thread
  let b ← W.truth d
  if b = true then do
    return ()
  else do
    do_ W "super().append(_)" [self, thread]
    return ()
/-- keeps the threads in the list -/
def threadsPopAll_w1 : O → M U O O := fun self => do
  let r ← W.call "_[:]" [self]
  return r
/-- gives the list itself, which is empty then -/
def threadsPopAll_w2 : O → M U O O := fun self => do
  let r ← W.call "_[:]" [self]
  do_ W "_[:] = _" [self, (W.lst [])]
  return self
/-- goes over the list itself -/
def threadsJoin_w1 (n : Nat) : O → M U O Unit := fun self => do
  let l := self
  let u ← over W n l () fun u t => do
    do_ W "_.join()" [t]
    return ()
  return ()
/-- asks only whether they have ended -/
def threadsJoin_w2 (n : Nat) : O → M U O Unit := fun self => do
  let l ← W.call "_.pop_all()" [self]
  let u ← over W n l () fun u t => do
    do_ W "_.is_alive()" [t]
    return ()
  return ()
/-- keeps those that have ended -/
def threadsReap_w1 (n : Nat) : O → M U O Unit := fun self => do
  let l ← over W n self ([] : List O) fun l t => do
    let a ← W.call "_.is_alive()" [t]
    let b ← W.truth a
    if b = true then do
      return l
    else do
      return (l ++ [t])
  do_ W "_[:] = _" [self, (W.lst l)]
  return ()
/-- turns the order round -/
def threadsReap_w2 (n : Nat) : O → M U O Unit := fun self => do
  let l ← over W n self ([] : List O) fun l t => do
    let a ← W.call "_.is_alive()" [t]
    let b ← W.truth a
    if b = true then do
      return (t :: l)
    else do
      return l
  do_ W "_[:] = _" [self, (W.lst l)]
  return ()
/-- gives the thread -/
def noThreadsAppend_w1 : O × O → M U O O := fun (self, thread) => do
  let _ := W
  return thread
/-- gives itself -/
def noThreadsJoin_w1 : O → M U O O := fun self => do
  let _ := W
  return self
/-- leaves the connection open -/
def threadRun_w1 : O × O × O → M U O Unit := fun (self, request, client) => do
  finallyX (do
    tryX (do
      do_ W "_.finish_request(_, _)" [self, request, client]
      return ()) (on W "Exception" fun e => do
      do_ W "_.handle_error(_, _)" [self, request, client]
      return ())) (do
    return ())
/-- lets an exception end the thread without `handle_error` -/
def threadRun_w2 : O × O × O → M U O Unit := fun (self, request, client) => do
  finallyX (do
    tryX (do
      do_ W "_.finish_request(_, _)" [self, request, client]
      return ()) (on W "Exception" fun e => do
      raise e)) (do
    do_ W "_.shutdown_request(_)" [self, request]
    return ())
/-- goes on after a SystemExit or KeyboardInterrupt too, with a message -/
def threadRun_w3 : O × O × O → M U O Unit := fun (self, request, client) => do
  finallyX (do
    tryX (do
      do_ W "_.finish_request(_, _)" [self, request, client]
      return ()) (on W "BaseException" fun e => do
      do_ W "_.handle_error(_, _)" [self, request, client]
      return ())) (do
    do_ W "_.shutdown_request(_)" [self, request]
    return ())
/-- does not start the thread -/
def threadProcess_w1 : O × O × O → M U O Unit := fun (self, request, client) => do
  let b ← W.attr "block_on_close" self
  let b ← W.truth b
  let u ← (do
    if b = false then do
      return ()
    else do
      let v ← W.call "vars(_)" [self]
      let l ← W.call "_Threads()" []
      do_ W "_.setdefault(_, _)" [v, (W.s "_threads"), l]
      return ())
  let g ← W.attr "process_request_thread" self
  let t ← W.call "threading.Thread(target=_, args=_)" [g, (W.tup [request, client])]
  let d ← W.attr "daemon_threads" self
  W.setattr "daemon" t d
  let l ← W.attr "_threads" self
  do_ W "_.append(_)" [l, t]
  return ()
/-- runs the request itself, in the thread of the server -/
def threadProcess_w2 : O × O × O → M U O Unit := fun (self, request, client) => do
  let b ← W.attr "block_on_close" self
  let b ← W.truth b
  let u ← (do
    if b = false then do
      return ()
    else do
      let v ← W.call "vars(_)" [self]
      let l ← W.call "_Threads()" []
      do_ W "_.setdefault(_, _)" [v, (W.s "_threads"), l]
      return ())
  let g ← W.attr "process_request_thread" self
  let t ← W.call "threading.Thread(target=_, args=_)" [g, (W.tup [request, client])]
  let d ← W.attr "daemon_threads" self
  W.setattr "daemon" t d
  let l ← W.attr "_threads" self
  do_ W "_.append(_)" [l, t]
  do_ W "_.run()" [t]
  return ()
/-- sets `daemon` after the thread is started, which is an error -/
def threadProcess_w3 : O × O × O → M U O Unit := fun (self, request, client) => do
  let b ← W.attr "block_on_close" self
  let b ← W.truth b
  let u ← (do
    if b = false then do
      return ()
    else do
      let v ← W.call "vars(_)" [self]
      let l ← W.call "_Threads()" []
      do_ W "_.setdefault(_, _)" [v, (W.s "_threads"), l]
      return ())
  let g ← W.attr "process_request_thread" self
  let t ← W.call "threading.Thread(target=_, args=_)" [g, (W.tup [request, client])]
  let d ← W.attr "daemon_threads" self
  let l ← W.attr "_threads" self
  do_ W "_.append(_)" [l, t]
  do_ W "_.start()" [t]
  W.setattr "daemon" t d
  return ()
/-- does not remember the thread, so that `server_close` does not wait for it -/
def threadProcess_w4 : O × O × O → M U O Unit := fun (self, request, client) => do
  let b ← W.attr "block_on_close" self
  let b ← W.truth b
  let u ← (do
    if b = false then do
      return ()
    else do
      let v ← W.call "vars(_)" [self]
      let l ← W.call "_Threads()" []
      do_ W "_.setdefault(_, _)" [v, (W.s "_threads"), l]
      return ())
  let g ← W.attr "process_request_thread" self
  let t ← W.call "threading.Thread(target=_, args=_)" [g, (W.tup [request, client])]
  let d ← W.attr "daemon_threads" self
  W.setattr "daemon" t d
  let l ← W.attr "_threads" self
  do_ W "_.start()" [t]
  return ()
/-- does not wait for the threads -/
def threadServerClose_w1 : O → M U O Unit := fun self => do
  do_ W "super().server_close()" [self]
  let l ← W.attr "_threads" self
  return ()
/-- waits before the socket is closed -/
def threadServerClose_w2 : O → M U O Unit := fun self => do
  let l ← W.attr "_threads" self
  do_ W "_.join()" [l]
  do_ W "super().server_close()" [self]
  return ()
/-- does not finish after an error of `handle` -/
def handlerInit_w1 : O × O × O × O → M U O Unit := fun (self, request, client, server) => do
  W.setattr "request" self request
  W.setattr "client_address" self client
  W.setattr "server" self server
  do_ W "_.setup()" [self]
  do_ W "_.handle()" [self]
  do_ W "_.finish()" [self]
  return ()
/-- exchanges the request and the server -/
def handlerInit_w2 : O × O × O × O → M U O Unit := fun (self, request, client, server) => do
  W.setattr "request" self server
  W.setattr "client_address" self client
  W.setattr "server" self request
  do_ W "_.setup()" [self]
  finallyX (do
    do_ W "_.handle()" [self]
    return ()) (do
    do_ W "_.finish()" [self]
    return ())
/-- handles before `setup` -/
def handlerInit_w3 : O × O × O × O → M U O Unit := fun (self, request, client, server) => do
  W.setattr "request" self request
  W.setattr "client_address" self client
  W.setattr "server" self server
  do_ W "_.handle()" [self]
  finallyX (do
    do_ W "_.setup()" [self]
    return ()) (do
    do_ W "_.finish()" [self]
    return ())
/-- gives the handler -/
def handlerSetup_w1 : O → M U O O := fun self => do
  let _ := W
  return self
/-- gives the handler -/
def handlerHandle_w1 : O → M U O O := fun self => do
  let _ := W
  return self
/-- gives the handler -/
def handlerFinish_w1 : O → M U O O := fun self => do
  let _ := W
  return self
/-- takes the size of the buffer for reading also for writing -/
def streamSetup_w1 : O → M U O Unit := fun self => do
  let r ← W.attr "request" self
  W.setattr "connection" self r
  setTimeout W self
  noDelay W self
  let c ← W.attr "connection" self
  let v ← W.attr "rbufsize" self
  let f ← W.call "_.makefile(_, _)" [c, (W.s "rb"), v]
  W.setattr "rfile" self f
  let v ← W.attr "wbufsize" self
  let b ← W.test "_ == _" [v, (W.int 0)]
  if b = true then do
    let c ← W.attr "connection" self
    let f ← W.call "_SocketWriter(_)" [c]
    W.setattr "wfile" self f
    return ()
  else do
    let c ← W.attr "connection" self
    let v2 ← W.attr "rbufsize" self
    let f ← W.call "_.makefile(_, _)" [c, (W.s "wb"), v2]
    W.setattr "wfile" self f
    return ()
/-- does not set the timeout -/
def streamSetup_w2 : O → M U O Unit := fun self => do
  let r ← W.attr "request" self
  W.setattr "connection" self r
  noDelay W self
  let c ← W.attr "connection" self
  let v ← W.attr "rbufsize" self
  let f ← W.call "_.makefile(_, _)" [c, (W.s "rb"), v]
  W.setattr "rfile" self f
  let v ← W.attr "wbufsize" self
  let b ← W.test "_ == _" [v, (W.int 0)]
  if b = true then do
    let c ← W.attr "connection" self
    let f ← W.call "_SocketWriter(_)" [c]
    W.setattr "wfile" self f
    return ()
  else do
    let c ← W.attr "connection" self
    let v ← W.attr "wbufsize" self
    let f ← W.call "_.makefile(_, _)" [c, (W.s "wb"), v]
    W.setattr "wfile" self f
    return ()
/-- opens both files for reading -/
def streamSetup_w3 : O → M U O Unit := fun self => do
  let r ← W.attr "request" self
  W.setattr "connection" self r
  setTimeout W self
  noDelay W self
  let c ← W.attr "connection" self
  let v ← W.attr "rbufsize" self
  let f ← W.call "_.makefile(_, _)" [c, (W.s "rb"), v]
  W.setattr "rfile" self f
  let v ← W.attr "wbufsize" self
  let b ← W.test "_ == _" [v, (W.int 0)]
  if b = true then do
    let c ← W.attr "connection" self
    let f ← W.call "_SocketWriter(_)" [c]
    W.setattr "wfile" self f
    return ()
  else do
    let c ← W.attr "connection" self
    let v ← W.attr "wbufsize" self
    let f ← W.call "_.makefile(_, _)" [c, (W.s "rb"), v]
    W.setattr "wfile" self f
    return ()
/-- writes through a buffer when the size is 0 -/
def streamSetup_w4 : O → M U O Unit := fun self => do
  let r ← W.attr "request" self
  W.setattr "connection" self r
  setTimeout W self
  noDelay W self
  let c ← W.attr "connection" self
  let v ← W.attr "rbufsize" self
  let f ← W.call "_.makefile(_, _)" [c, (W.s "rb"), v]
  W.setattr "rfile" self f
  let v ← W.attr "wbufsize" self
  let b := false
  if b = true then do
    let c ← W.attr "connection" self
    let f ← W.call "_SocketWriter(_)" [c]
    W.setattr "wfile" self f
    return ()
  else do
    let c ← W.attr "connection" self
    let v ← W.attr "wbufsize" self
    let f ← W.call "_.makefile(_, _)" [c, (W.s "wb"), v]
    W.setattr "wfile" self f
    return ()
/-- lets an OSError of `flush` go on, so that nothing is closed -/
def streamFinish_w1 : O → M U O Unit := fun self => do
  let f ← W.attr "wfile" self
  let d ← W.attr "closed" f
  let b ← W.truth d
  let u ← (do
    if b = true then do
      return ()
    else do
      tryX (do
        let f ← W.attr "wfile" self
        do_ W "_.flush()" [f]
        return ()) (on W "InterruptedError" fun e => do
        return ()))
  let f ← W.attr "wfile" self
  do_ W "_.close()" [f]
  let f ← W.attr "rfile" self
  do_ W "_.close()" [f]
  return ()
/-- flushes a file that is closed, which is a ValueError -/
def streamFinish_w2 : O → M U O Unit := fun self => do
  let f ← W.attr "wfile" self
  let d ← W.attr "closed" f
  let b := false
  let u ← (do
    if b = true then do
      return ()
    else do
      tryX (do
        let f ← W.attr "wfile" self
        do_ W "_.flush()" [f]
        return ()) (on W "OSError" fun e => do
        return ()))
  let f ← W.attr "wfile" self
  do_ W "_.close()" [f]
  let f ← W.attr "rfile" self
  do_ W "_.close()" [f]
  return ()
/-- leaves `rfile` open -/
def streamFinish_w3 : O → M U O Unit := fun self => do
  let f ← W.attr "wfile" self
  let d ← W.attr "closed" f
  let b ← W.truth d
  let u ← (do
    if b = true then do
      return ()
    else do
      tryX (do
        let f ← W.attr "wfile" self
        do_ W "_.flush()" [f]
        return ()) (on W "OSError" fun e => do
        return ()))
  let f ← W.attr "wfile" self
  do_ W "_.close()" [f]
  return ()
/-- stores it under another name -/
def writerInit_w1 : O × O → M U O Unit := fun (self, sock) => do
  W.setattr "sock" self sock
  return ()
/-- says no -/
def writerWritable_w1 : O → M U O O := fun self => do
  return (W.bool false)
/-- sends only a part, as `send` does -/
def writerWrite_w1 : O × O → M U O O := fun (self, b1) => do
  let c ← W.attr "_sock" self
  do_ W "_.send(_)" [c, b1]
  let m ← W.call "memoryview(_)" [b1]
  let r ← withE W m fun view => do
    W.attr "nbytes" view
  return r
/-- gives the number of items -/
def writerWrite_w2 : O × O → M U O O := fun (self, b1) => do
  let c ← W.attr "_sock" self
  do_ W "_.sendall(_)" [c, b1]
  let m ← W.call "memoryview(_)" [b1]
  let r ← withE W m fun view => do
    let n1 ← W.num "len(_)" [view]
    return (W.int n1)
  return r
/-- does not send -/
def writerWrite_w3 : O × O → M U O O := fun (self, b1) => do
  let c ← W.attr "_sock" self
  let m ← W.call "memoryview(_)" [b1]
  let r ← withE W m fun view => do
    W.attr "nbytes" view
  return r
/-- gives the socket itself -/
def writerFileno_w1 : O → M U O O := fun self => do
  let c ← W.attr "_sock" self
  return c
/-- asks itself -/
def writerFileno_w2 : O → M U O O := fun self => do
  let c ← W.attr "_sock" self
  W.call "_.fileno()" [self]
/-- begins the answer with the packet -/
def gramSetup_w1 : O → M U O Unit := fun self => do
  let c ← W.call "from io import BytesIO" []
  let r ← W.attr "request" self
  let p ← W.pair r
  W.setattr "packet" self p.1
  W.setattr "socket" self p.2
  let d ← W.attr "packet" self
  let f ← W.call "_(_)" [c, d]
  W.setattr "rfile" self f
  let f ← W.call "_(_)" [c, d]
  W.setattr "wfile" self f
  return ()
/-- exchanges the packet and the socket -/
def gramSetup_w2 : O → M U O Unit := fun self => do
  let c ← W.call "from io import BytesIO" []
  let r ← W.attr "request" self
  let p ← W.pair r
  W.setattr "packet" self p.2
  W.setattr "socket" self p.1
  let d ← W.attr "packet" self
  let f ← W.call "_(_)" [c, d]
  W.setattr "rfile" self f
  let f ← W.call "_()" [c]
  W.setattr "wfile" self f
  return ()
/-- sends the packet back -/
def gramFinish_w1 : O → M U O Unit := fun self => do
  let c ← W.attr "socket" self
  let f ← W.attr "rfile" self
  let v ← W.call "_.getvalue()" [f]
  let a ← W.attr "client_address" self
  do_ W "_.sendto(_, _)" [c, v, a]
  return ()
/-- sends it to nobody named -/
def gramFinish_w2 : O → M U O Unit := fun self => do
  let c ← W.attr "socket" self
  let f ← W.attr "wfile" self
  let v ← W.call "_.getvalue()" [f]
  let a ← W.attr "client_address" self
  do_ W "_.send(_)" [c, v]
  return ()
/-- does not warn -/
def modGetattr_w1 : O → M U O O := fun name => do
  let b ← W.test "_ == _" [name, (W.s "__version__")]
  if b = true then do
    let d ← W.call "from warnings import _deprecated" []
    return (W.s "0.4")
  else do
    let t ← W.repr name
    raise (W.exc "AttributeError" [(W.str (cs "module 'socketserver' has no attribute " ++ t))])
/-- announces the wrong version -/
def modGetattr_w2 : O → M U O O := fun name => do
  let b ← W.test "_ == _" [name, (W.s "__version__")]
  if b = true then do
    let d ← W.call "from warnings import _deprecated" []
    do_ W "_(_, remove=_)" [d, (W.s "__version__"), (W.tup [W.int 3, W.int 21])]
    return (W.s "0.4")
  else do
    let t ← W.repr name
    raise (W.exc "AttributeError" [(W.str (cs "module 'socketserver' has no attribute " ++ t))])
/-- gives None for an unknown name -/
def modGetattr_w3 : O → M U O O := fun name => do
  let b ← W.test "_ == _" [name, (W.s "__version__")]
  if b = true then do
    let d ← W.call "from warnings import _deprecated" []
    do_ W "_(_, remove=_)" [d, (W.s "__version__"), (W.tup [W.int 3, W.int 20])]
    return (W.s "0.4")
  else do
    return W.none
end
end PyLean.CoreLibs.SockServMod
