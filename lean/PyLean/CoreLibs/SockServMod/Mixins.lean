import PyLean.CoreLibs.SockServMod.Base

/-! Lib/socketserver.py:563-869, CPython 3.15.2: the mix-ins for processes and threads, the request handlers, `_SocketWriter` and `__getattr__`, over the world of steps -/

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

/-- `os.waitpid(-1, 0)`, unpacked into two, and the first is discarded from `active_children`; after a ChildProcessError it is cleared. Did no other OSError end the loop? -/
def reapOne (self : O) : M U O Bool := do
  tryX (do
    let x ← W.call "os.waitpid(_, _)" [(W.int (-1)), (W.int 0)]
    let p ← W.pair x
    let a ← W.attr "active_children" self
    do_ W "_.discard(_)" [a, p.1]
    return true) (on2 W "ChildProcessError" (fun e => do
    let a ← W.attr "active_children" self
    do_ W "_.clear()" [a]
    return true) "OSError" fun e => do
    return false)
/-- As long as `active_children` has at least `max_children` members, one child is waited for, until an OSError that is no ChildProcessError. -/
def reapMany (n : Nat) (self : O) : M U O Unit := do
  let r ← whileX W (fun u => do
    let a ← W.attr "active_children" self
    let l ← W.num "len(_)" [a]
    let m ← W.attr "max_children" self
    let b ← W.test "_ >= _" [(W.int l), m]
    if b = false then do
      return .inr ()
    else do
      let b ← reapOne W self
      if b = true then do
        return .inl ()
      else do
        return .inr ()) n ()
  return r
/-- The number is discarded from `active_children`; if this raises a ChildProcessError it is tried once more, and another OSError is ignored. -/
def dropChild (self : O) (pid : O) : M U O Unit := do
  tryX (do
    let a ← W.attr "active_children" self
    do_ W "_.discard(_)" [a, pid]
    return ()) (on2 W "ChildProcessError" (fun e => do
    let a ← W.attr "active_children" self
    do_ W "_.discard(_)" [a, pid]
    return ()) "OSError" fun e => do
    return ())
/-- `os.waitpid(pid, flags)` with 0 if `blocking` is true, else WNOHANG; the first of the two that it gives, which is 0 for a child that runs, is discarded from `active_children`, and after a ChildProcessError the number itself is; another OSError is ignored. -/
def reapThis (self : O) (blocking : O) (pid : O) : M U O Unit := do
  let r ← (tryX (do
    let b ← W.truth blocking
    let f := if b = true then W.int 0 else W.glob "os.WNOHANG"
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
/-- Lib/socketserver.py:563-596 -/
def collectChildren (n : Nat) : O × Option O → M U O Unit := fun (self, blocking') => do
  let blocking := blocking'.getD (W.bool false)
  let a ← W.attr "active_children" self
  if W.isNone a = true then do
    return ()
  else do
    reapMany W n self
    let a ← W.attr "active_children" self
    let l ← W.call "_.copy()" [a]
    let u ← over W n l () fun u pid => do
      reapThis W self blocking pid
    return ()
/-- Lib/socketserver.py:598-603 -/
def forkTimeout : O → M U O Unit := fun self => do
  do_ W "_.collect_children()" [self]
  return ()
/-- Lib/socketserver.py:605-610 -/
def forkActions : O → M U O Unit := fun self => do
  do_ W "_.collect_children()" [self]
  return ()
/-- `shutdown_request(request)`, and then in each case `os._exit(status)` -/
def childEnd (self : O) (request : O) (status : O) : M U O Unit := do
  finallyX (do
    do_ W "_.shutdown_request(_)" [self, request]
    return ()) (do
    do_ W "os._exit(_)" [status]
    return ())
/-- `finish_request`; after an Exception `handle_error`. Then in each case the end, with the status 0 if `finish_request` did not raise, else 1. Another exception, or one of `handle_error`, would go on after that. -/
def childRun (self : O) (request : O) (client : O) : M U O Unit := do
  let r ← (tryX (do
    tryX (do
      do_ W "_.finish_request(_, _)" [self, request, client]
      return (W.int 0)) (on W "Exception" fun e => do
      do_ W "_.handle_error(_, _)" [self, request, client]
      return (W.int 1))) (onAll fun e => do
    childEnd W self request (W.int 1)
    raise e))
  childEnd W self request r
/-- Lib/socketserver.py:612-635 -/
def forkProcess : O × O × O → M U O Unit := fun (self, request, client) => do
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
    do_ W "_.close_request(_)" [self, request]
    return ()
/-- Lib/socketserver.py:637-639 -/
def forkServerClose : O → M U O Unit := fun self => do
  do_ W "super().server_close()" [self]
  let b ← W.attr "block_on_close" self
  do_ W "_.collect_children(blocking=_)" [self, b]
  return ()
/-- Lib/socketserver.py:646-650 -/
def threadsAppend : O × O → M U O Unit := fun (self, thread) => do
  do_ W "_.reap()" [self]
  let d ← W.attr "daemon" thread
  let b ← W.truth d
  if b = true then do
    return ()
  else do
    do_ W "super().append(_)" [self, thread]
    return ()
/-- Lib/socketserver.py:652-654 -/
def threadsPopAll : O → M U O O := fun self => do
  let r ← W.call "_[:]" [self]
  do_ W "_[:] = _" [self, (W.lst [])]
  return r
/-- Lib/socketserver.py:656-658 -/
def threadsJoin (n : Nat) : O → M U O Unit := fun self => do
  let l ← W.call "_.pop_all()" [self]
  let u ← over W n l () fun u t => do
    do_ W "_.join()" [t]
    return ()
  return ()
/-- Lib/socketserver.py:660-661 -/
def threadsReap (n : Nat) : O → M U O Unit := fun self => do
  let l ← over W n self ([] : List O) fun l t => do
    let a ← W.call "_.is_alive()" [t]
    let b ← W.truth a
    if b = true then do
      return (l ++ [t])
    else do
      return l
  do_ W "_[:] = _" [self, (W.lst l)]
  return ()
/-- Lib/socketserver.py:668-669 -/
def noThreadsAppend : O × O → M U O O := fun (self, thread) => do
  return W.none
/-- Lib/socketserver.py:671-672 -/
def noThreadsJoin : O → M U O O := fun self => do
  return W.none
/-- Lib/socketserver.py:687-698 -/
def threadRun : O × O × O → M U O Unit := fun (self, request, client) => do
  finallyX (do
    tryX (do
      do_ W "_.finish_request(_, _)" [self, request, client]
      return ()) (on W "Exception" fun e => do
      do_ W "_.handle_error(_, _)" [self, request, client]
      return ())) (do
    do_ W "_.shutdown_request(_)" [self, request]
    return ())
/-- Lib/socketserver.py:700-708 -/
def threadProcess : O × O × O → M U O Unit := fun (self, request, client) => do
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
  do_ W "_.start()" [t]
  return ()
/-- Lib/socketserver.py:710-712 -/
def threadServerClose : O → M U O Unit := fun self => do
  do_ W "super().server_close()" [self]
  let l ← W.attr "_threads" self
  do_ W "_.join()" [l]
  return ()
/-- Lib/socketserver.py:757-765 -/
def handlerInit : O × O × O × O → M U O Unit := fun (self, request, client, server) => do
  W.setattr "request" self request
  W.setattr "client_address" self client
  W.setattr "server" self server
  do_ W "_.setup()" [self]
  finallyX (do
    do_ W "_.handle()" [self]
    return ()) (do
    do_ W "_.finish()" [self]
    return ())
/-- Lib/socketserver.py:767-768 -/
def handlerSetup : O → M U O O := fun self => do
  return W.none
/-- Lib/socketserver.py:770-771 -/
def handlerHandle : O → M U O O := fun self => do
  return W.none
/-- Lib/socketserver.py:773-774 -/
def handlerFinish : O → M U O O := fun self => do
  return W.none
/-- If `timeout` is not None, it is read again, and `settimeout` of `connection` is called with it. -/
def setTimeout (self : O) : M U O Unit := do
  let t ← W.attr "timeout" self
  if W.isNone t = true then do
    return ()
  else do
    let c ← W.attr "connection" self
    let t ← W.attr "timeout" self
    do_ W "_.settimeout(_)" [c, t]
    return ()
/-- If `disable_nagle_algorithm` is true, `setsockopt(IPPROTO_TCP, TCP_NODELAY, True)` of `connection` -/
def noDelay (self : O) : M U O Unit := do
  let d ← W.attr "disable_nagle_algorithm" self
  let b ← W.truth d
  if b = false then do
    return ()
  else do
    let c ← W.attr "connection" self
    do_ W "_.setsockopt(_, _, _)" [c, (W.glob "socket.IPPROTO_TCP"), (W.glob "socket.TCP_NODELAY"), (W.bool true)]
    return ()
/-- Lib/socketserver.py:806-817 -/
def streamSetup : O → M U O Unit := fun self => do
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
    let f ← W.call "_.makefile(_, _)" [c, (W.s "wb"), v]
    W.setattr "wfile" self f
    return ()
/-- Lib/socketserver.py:819-828 -/
def streamFinish : O → M U O Unit := fun self => do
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
  let f ← W.attr "rfile" self
  do_ W "_.close()" [f]
  return ()
/-- Lib/socketserver.py:835-836 -/
def writerInit : O × O → M U O Unit := fun (self, sock) => do
  W.setattr "_sock" self sock
  return ()
/-- Lib/socketserver.py:838-839 -/
def writerWritable : O → M U O O := fun self => do
  return (W.bool true)
/-- Lib/socketserver.py:841-844 -/
def writerWrite : O × O → M U O O := fun (self, b1) => do
  let c ← W.attr "_sock" self
  do_ W "_.sendall(_)" [c, b1]
  let m ← W.call "memoryview(_)" [b1]
  let r ← withE W m fun view => do
    W.attr "nbytes" view
  return r
/-- Lib/socketserver.py:846-847 -/
def writerFileno : O → M U O O := fun self => do
  let c ← W.attr "_sock" self
  W.call "_.fileno()" [c]
/-- Lib/socketserver.py:853-857 -/
def gramSetup : O → M U O Unit := fun self => do
  let c ← W.call "from io import BytesIO" []
  let r ← W.attr "request" self
  let p ← W.pair r
  W.setattr "packet" self p.1
  W.setattr "socket" self p.2
  let d ← W.attr "packet" self
  let f ← W.call "_(_)" [c, d]
  W.setattr "rfile" self f
  let f ← W.call "_()" [c]
  W.setattr "wfile" self f
  return ()
/-- Lib/socketserver.py:859-860 -/
def gramFinish : O → M U O Unit := fun self => do
  let c ← W.attr "socket" self
  let f ← W.attr "wfile" self
  let v ← W.call "_.getvalue()" [f]
  let a ← W.attr "client_address" self
  do_ W "_.sendto(_, _)" [c, v, a]
  return ()
/-- Lib/socketserver.py:863-869 -/
def modGetattr : O → M U O O := fun name => do
  let b ← W.test "_ == _" [name, (W.s "__version__")]
  if b = true then do
    let d ← W.call "from warnings import _deprecated" []
    do_ W "_(_, remove=_)" [d, (W.s "__version__"), (W.tup [W.int 3, W.int 20])]
    return (W.s "0.4")
  else do
    let t ← W.repr name
    raise (W.exc "AttributeError" [(W.str (cs "module 'socketserver' has no attribute " ++ t))])
end
end PyLean.CoreLibs.SockServMod
