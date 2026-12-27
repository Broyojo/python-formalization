import PyLean.CoreLibs.SockServMod.Servers

/-! What these functions of Lib/socketserver.py return, raise, change and call, for every outside -/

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

/-- `server_address` and `RequestHandlerClass` are stored; then `__is_shut_down` is a new `threading.Event()` and `__shutdown_request` False. -/
def BaseInitIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let address := a.2.1; let handler := a.2.2
  put "server_address" self address; put "RequestHandlerClass" self handler; after e := W.call "threading.Event()" []; put "__is_shut_down" self e;
  put "__shutdown_request" self (W.bool false); gives ()
theorem baseInit_only : Only (fun a s R => BaseInitIs W a s (Ret R) (Err R)) (baseInit W) := by same_p baseInit BaseInitIs []
/-- None; no step is made. The body is constant. -/
def BaseActivateIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  gives W.none
theorem baseActivate_only : Only (fun a s R => BaseActivateIs W a s (Ret R) (Err R)) (baseActivate W) := by same_p baseActivate BaseActivateIs []
/-- As long as `__shutdown_request` is false: `select(poll_interval)`; if `__shutdown_request` is true then, the loop ends, and what is ready is not looked at. If something is ready, `_handle_request_noblock()`; then `service_actions()`. -/
def ServeLoopIs (n : Nat) (h : O → U → Prop) (self : O) (selector : O) (interval : O) (s : U) (k : Unit → U → Prop) : Prop :=
  While W h (fun u s k =>
    after b := W.attr "__shutdown_request" self; after b := W.truth b; if b = true then
      gives (.inr ())
    else
    after y := W.call "_.select(_)" [selector, interval]; after b := W.attr "__shutdown_request" self; after b := W.truth b; if b = true then
      gives (.inr ())
    else
    after b := W.truth y; let k := fun v (s : U) => (
      then! W.call "_.service_actions()" [self]; gives (.inl ()) : Prop)
    if b = false then
      gives ()
    else
    then! W.call "_._handle_request_noblock()" [self]; gives ()) n () s fun r s =>
  gives r
theorem serveLoop_is {n : Nat} {h : O → U → Prop} {self : O} {selector : O} {interval : O} {s : U} {k : Unit → U → Prop} : Tries (serveLoop W n self selector interval s) k h ↔ ServeLoopIs W n h self selector interval s k := by
  part_p serveLoop ServeLoopIs []
/-- `__shutdown_request` is False, and then `__is_shut_down` is set. -/
def ServeEndIs (h : O → U → Prop) (self : O) (s : U) (k : Unit → U → Prop) : Prop :=
  put "__shutdown_request" self (W.bool false); after e := W.attr "__is_shut_down" self; then! W.call "_.set()" [e]; gives ()
theorem serveEnd_is {h : O → U → Prop} {self : O} {s : U} {k : Unit → U → Prop} : Tries (serveEnd W self s) k h ↔ ServeEndIs W h self s k := by
  part_p serveEnd ServeEndIs []
/-- `__is_shut_down` is cleared. Then, with a new `_ServerSelector()` in a `with`, in which the server is registered for EVENT_READ: as long as `__shutdown_request` is false, `select(poll_interval)`; if `__shutdown_request` is true then, the loop ends, and what is ready is not looked at; if something is ready, `_handle_request_noblock()`; then `service_actions()`. At the end, also after an exception, `__shutdown_request` becomes False and then `__is_shut_down` is set; an exception goes on. (The names with two underscores are those of BaseServer: `_BaseServer__shutdown_request`.) -/
def ServeForeverIs (n : Nat) (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let interval := a.2.getD (W.glob "0.5")
  after e := W.attr "__is_shut_down" self; then! W.call "_.clear()" [e]; let k0 := k
  let h0 := h
  let k := fun v (s : U) => (let k := fun (_ : Unit) (s : U) => k0 v s
    ServeEndIs W h self s k : Prop)
  let h := fun (e : O) (s : U) => (let k := fun (_ : Unit) (s : U) => h0 e s
    ServeEndIs W h self s k : Prop)
  after p := W.call "_ServerSelector()" []; WithE W h p s (fun r s =>
  gives ()) fun selector s k h =>
    then! W.call "_.register(_, _)" [selector, self, (W.glob "selectors.EVENT_READ")]; ServeLoopIs W n h self selector interval s k
theorem serveForever_only (n : Nat) : Only (fun a s R => ServeForeverIs W n a s (Ret R) (Err R)) (serveForever W n) := by same_p serveForever ServeForeverIs [serveLoop_is, serveEnd_is]
/-- `__shutdown_request` becomes True, and then `wait()` of `__is_shut_down` is called. -/
def ShutdownItIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  put "__shutdown_request" self (W.bool true); after e := W.attr "__is_shut_down" self; then! W.call "_.wait()" [e]; gives ()
theorem shutdownIt_only : Only (fun a s R => ShutdownItIs W a s (Ret R) (Err R)) (shutdownIt W) := by same_p shutdownIt ShutdownItIs []
/-- None; no step is made. The body is constant. -/
def BaseActionsIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  gives W.none
theorem baseActions_only : Only (fun a s R => BaseActionsIs W a s (Ret R) (Err R)) (baseActions W) := by same_p baseActions BaseActionsIs []
/-- `self.socket.gettimeout()`; if that is None, `self.timeout`; else, if `self.timeout` is not None, the smaller of the two -/
def LeastTimeIs (h : O → U → Prop) (self : O) (s : U) (k : O → U → Prop) : Prop :=
  after f := W.attr "socket" self; after t := W.call "_.gettimeout()" [f]; if W.isNone t = true then
    Go h (W.attr "timeout" self) s k
  else
  after v := W.attr "timeout" self; if W.isNone v = true then
    gives t
  else
  after v := W.attr "timeout" self; Go h (W.call "min(_, _)" [t, v]) s k
theorem leastTime_is {h : O → U → Prop} {self : O} {s : U} {k : O → U → Prop} : Tries (leastTime W self s) k h ↔ LeastTimeIs W h self s k := by
  part_p leastTime LeastTimeIs []
/-- None for None, else the clock and the time -/
def TimeEndIs (h : O → U → Prop) (t : O) (s : U) (k : O → U → Prop) : Prop :=
  if W.isNone t = true then
    gives W.none
  else
  after c := W.call "time()" []; Go h (W.call "_ + _" [c, t]) s k
theorem timeEnd_is {h : O → U → Prop} {t : O} {s : U} {k : O → U → Prop} : Tries (timeEnd W t s) k h ↔ TimeEndIs W h t s k := by
  part_p timeEnd TimeEndIs []
/-- `select(timeout)`, again and again: if it is true, what `_handle_request_noblock()` gives; else, if there is a timeout, it becomes the rest until the end time, and if that is less than 0, what `handle_timeout()` gives. -/
def WaitOneIs (n : Nat) (h : O → U → Prop) (self : O) (selector : O) (t : O) (deadline : O) (s : U) (k : O → U → Prop) : Prop :=
  While W h (fun t s k =>
    after y := W.call "_.select(_)" [selector, t]; after b := W.truth y; if b = true then
      after v := W.call "_._handle_request_noblock()" [self]; gives (.inr v)
    else
    if W.isNone t = true then
      gives (.inl t)
    else
    after c := W.call "time()" []; after t := W.call "_ - _" [deadline, c]; after b := W.test "_ < _" [t, (W.int 0)]; if b = false then
      gives (.inl t)
    else
    after v := W.call "_.handle_timeout()" [self]; gives (.inr v)) n t s fun r s =>
  gives r
theorem waitOne_is {n : Nat} {h : O → U → Prop} {self : O} {selector : O} {t : O} {deadline : O} {s : U} {k : O → U → Prop} : Tries (waitOne W n self selector t deadline s) k h ↔ WaitOneIs W n h self selector t deadline s k := by
  part_p waitOne WaitOneIs []
/-- The timeout is `self.socket.gettimeout()`; if that is None, `self.timeout`; else, if `self.timeout` is not None, the smaller of the two. If it is not None the end time is the clock and the timeout. Then, with a new `_ServerSelector()` in a `with`, in which the server is registered for EVENT_READ: `select(timeout)`; if it is true, the result is what `_handle_request_noblock()` gives. Else, if there is a timeout, it becomes the rest until the end time, and if that is less than 0, the result is what `handle_timeout()` gives; else `select` again. -/
def HandleRequestIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  LeastTimeIs W h self s fun t s =>
  TimeEndIs W h t s fun deadline s =>
  after p := W.call "_ServerSelector()" []; WithE W h p s (fun r s =>
  gives r) fun selector s k h =>
    then! W.call "_.register(_, _)" [selector, self, (W.glob "selectors.EVENT_READ")]; WaitOneIs W n h self selector t deadline s k
theorem handleRequest_only (n : Nat) : Only (fun a s R => HandleRequestIs W n a s (Ret R) (Err R)) (handleRequest W n) := by same_p handleRequest HandleRequestIs [leastTime_is, timeEnd_is, waitOne_is]
/-- `process_request`; after an Exception `handle_error` and then `shutdown_request`, and it does not go on; after any other exception `shutdown_request`, and it goes on. -/
def HandleBothIs (h : O → U → Prop) (self : O) (request : O) (client : O) (s : U) (k : O → U → Prop) : Prop :=
  let h := fun (e : O) (s : U) => (
    if W.isExc "Exception" e = true then
      then! W.call "_.handle_error(_, _)" [self, request, client]; then! W.call "_.shutdown_request(_)" [self, request]; gives W.none
    else then! W.call "_.shutdown_request(_)" [self, request]; h e s : Prop)
  then! W.call "_.process_request(_, _)" [self, request, client]; gives W.none
theorem handleBoth_is {h : O → U → Prop} {self : O} {request : O} {client : O} {s : U} {k : O → U → Prop} : Tries (handleBoth W self request client s) k h ↔ HandleBothIs W h self request client s k := by
  part_p handleBoth HandleBothIs []
/-- `get_request()`, unpacked into the request and the address; after an OSError of this, nothing more. If `verify_request` of both is true, `process_request` of both; after an Exception of it `handle_error` of both and then `shutdown_request` of the request, and it does not go on; after any other exception `shutdown_request`, and it goes on. If `verify_request` is false, `shutdown_request`. The result is None. -/
def HandleNoblockIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  let k := fun r (s : U) => (
    if r.1 = false then
      gives W.none
    else
    after y := W.call "_.verify_request(_, _)" [self, r.2.1, r.2.2]; after b := W.truth y; if b = true then
      HandleBothIs W h self r.2.1 r.2.2 s k
    else
    then! W.call "_.shutdown_request(_)" [self, r.2.1]; gives W.none : Prop)
  let h := fun (e : O) (s : U) => (
    if W.isExc "OSError" e = true then
      gives (false, (W.none, W.none))
    else h e s : Prop)
  after x := W.call "_.get_request()" [self]; after p := W.pair x; gives (true, p)
theorem handleNoblock_only : Only (fun a s R => HandleNoblockIs W a s (Ret R) (Err R)) (handleNoblock W) := by same_p handleNoblock HandleNoblockIs [handleBoth_is]
/-- None; no step is made. The body is constant. -/
def BaseTimeoutIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  gives W.none
theorem baseTimeout_only : Only (fun a s R => BaseTimeoutIs W a s (Ret R) (Err R)) (baseTimeout W) := by same_p baseTimeout BaseTimeoutIs []
/-- True, whatever the arguments are; no step is made. The body is constant. -/
def BaseVerifyIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let request := a.2.1; let client := a.2.2
  gives (W.bool true)
theorem baseVerify_only : Only (fun a s R => BaseVerifyIs W a s (Ret R) (Err R)) (baseVerify W) := by same_p baseVerify BaseVerifyIs []
/-- `finish_request` of the request and the address, and then `shutdown_request` of the request; after an exception of the first the second is not called here. -/
def BaseProcessIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let request := a.2.1; let client := a.2.2
  then! W.call "_.finish_request(_, _)" [self, request, client]; then! W.call "_.shutdown_request(_)" [self, request]; gives ()
theorem baseProcess_only : Only (fun a s R => BaseProcessIs W a s (Ret R) (Err R)) (baseProcess W) := by same_p baseProcess BaseProcessIs []
/-- None; no step is made. The body is constant. -/
def BaseServerCloseIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  gives W.none
theorem baseServerClose_only : Only (fun a s R => BaseServerCloseIs W a s (Ret R) (Err R)) (baseServerClose W) := by same_p baseServerClose BaseServerCloseIs []
/-- `RequestHandlerClass` is called with the request, the address and the server; the object is dropped. -/
def BaseFinishIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let request := a.2.1; let client := a.2.2
  then! W.call "_.RequestHandlerClass(_, _, _)" [self, request, client, self]; gives ()
theorem baseFinish_only : Only (fun a s R => BaseFinishIs W a s (Ret R) (Err R)) (baseFinish W) := by same_p baseFinish BaseFinishIs []
/-- `close_request(request)` -/
def BaseShutdownRequestIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let request := a.2
  then! W.call "_.close_request(_)" [self, request]; gives ()
theorem baseShutdownRequest_only : Only (fun a s R => BaseShutdownRequestIs W a s (Ret R) (Err R)) (baseShutdownRequest W) := by same_p baseShutdownRequest BaseShutdownRequestIs []
/-- None, whatever the request is; no step is made. The body is constant. -/
def BaseCloseRequestIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let request := a.2
  gives W.none
theorem baseCloseRequest_only : Only (fun a s R => BaseCloseRequestIs W a s (Ret R) (Err R)) (baseCloseRequest W) := by same_p baseCloseRequest BaseCloseRequestIs []
/-- To `sys.stderr`, each by `print`: 40 dashes, `Exception occurred during processing of request from` and the address, what `traceback.print_exc()` prints, and 40 dashes. `traceback` is imported after the first two. -/
def BaseErrorIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let request := a.2.1; let client := a.2.2
  let l := (W.str (List.replicate 40 45))
  then! W.call "print(_, file=_)" [l, (W.glob "sys.stderr")]; then! W.call "print(_, _, file=_)" [(W.s "Exception occurred during processing of request from"), client, (W.glob "sys.stderr")];
  after m := W.call "import traceback" []; then! W.call "_.print_exc()" [m]; then! W.call "print(_, file=_)" [l, (W.glob "sys.stderr")]; gives ()
theorem baseError_only : Only (fun a s R => BaseErrorIs W a s (Ret R) (Err R)) (baseError W) := by same_p baseError BaseErrorIs []
/-- The server itself; no step is made. The body is constant. -/
def BaseEnterIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  let _ := W
  gives self
theorem baseEnter_only : Only (fun a s R => BaseEnterIs W a s (Ret R) (Err R)) (baseEnter W) := by same_p baseEnter BaseEnterIs []
/-- `server_close()`, whatever the arguments are; the result is None, so an exception of the block goes on. -/
def BaseExitIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let args := a.2
  then! W.call "_.server_close()" [self]; gives W.none
theorem baseExit_only : Only (fun a s R => BaseExitIs W a s (Ret R) (Err R)) (baseExit W) := by same_p baseExit BaseExitIs []
/-- `BaseServer.__init__` with the address and the class; then `socket` is a new `socket.socket` of `address_family` and `socket_type`. If `bind_and_activate` is true, `server_bind()` and `server_activate()`; after any exception of the two `server_close()` is called and the exception goes on. -/
def TcpInitIs (a : O × O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let address := a.2.1; let handler := a.2.2.1; let activate := a.2.2.2.getD (W.bool true)
  then! W.call "BaseServer.__init__(_, _, _)" [self, address, handler]; after f := W.attr "address_family" self; after t := W.attr "socket_type" self;
  after c := W.call "socket.socket(_, _)" [f, t]; put "socket" self c; after b := W.truth activate; if b = false then
    gives ()
  else
  let h := fun (e : O) (s : U) => (
    then! W.call "_.server_close()" [self]; h e s : Prop)
  then! W.call "_.server_bind()" [self]; then! W.call "_.server_activate()" [self]; gives ()
theorem tcpInit_only : Only (fun a s R => TcpInitIs W a s (Ret R) (Err R)) (tcpInit W) := by same_p tcpInit TcpInitIs []
/-- Is `allow_reuse_port` true, has `socket` a SO_REUSEPORT, and is `address_family` equal to AF_INET or to AF_INET6? -/
def ReusePortIs (h : O → U → Prop) (self : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after v := W.attr "allow_reuse_port" self; after b := W.truth v; if b = false then
    gives false
  else
  after b := W.test "hasattr(_, 'SO_REUSEPORT')" [(W.glob "socket")]; if b = false then
    gives false
  else
  after f := W.attr "address_family" self; after b := W.test "_ == _" [f, (W.glob "socket.AF_INET")]; if b = true then
    gives true
  else
  Go h (W.test "_ == _" [f, (W.glob "socket.AF_INET6")]) s k
theorem reusePort_is {h : O → U → Prop} {self : O} {s : U} {k : Bool → U → Prop} : Tries (reusePort W self s) k h ↔ ReusePortIs W h self s k := by
  part_p reusePort ReusePortIs []
/-- Is `allow_reuse_address` true, and has `socket` a SO_REUSEADDR? -/
def ReuseAddressIs (h : O → U → Prop) (self : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after v := W.attr "allow_reuse_address" self; after b := W.truth v; if b = false then
    gives false
  else
  Go h (W.test "hasattr(_, 'SO_REUSEADDR')" [(W.glob "socket")]) s k
theorem reuseAddress_is {h : O → U → Prop} {self : O} {s : U} {k : Bool → U → Prop} : Tries (reuseAddress W self s) k h ↔ ReuseAddressIs W h self s k := by
  part_p reuseAddress ReuseAddressIs []
/-- If `allow_reuse_address` is true and `socket` has a SO_REUSEADDR, `setsockopt(SOL_SOCKET, SO_REUSEADDR, 1)` of the socket. If `allow_reuse_port` is true, `socket` has a SO_REUSEPORT and `address_family` is equal to AF_INET or AF_INET6, `setsockopt(SOL_SOCKET, SO_REUSEPORT, 1)`. Then `bind(server_address)`, and `server_address` becomes what `getsockname()` gives. -/
def TcpBindIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  ReuseAddressIs W h self s fun b s =>
  let k := fun u (s : U) => (
    ReusePortIs W h self s fun b s =>
    let k := fun u (s : U) => (
      after c := W.attr "socket" self; after a := W.attr "server_address" self; then! W.call "_.bind(_)" [c, a]; after c := W.attr "socket" self; after a := W.call "_.getsockname()" [c];
      put "server_address" self a; gives () : Prop)
    if b = false then
      gives ()
    else
    after c := W.attr "socket" self; then! W.call "_.setsockopt(_, _, _)" [c, (W.glob "socket.SOL_SOCKET"), (W.glob "socket.SO_REUSEPORT"), (W.int 1)]; gives () : Prop)
  if b = false then
    gives ()
  else
  after c := W.attr "socket" self; then! W.call "_.setsockopt(_, _, _)" [c, (W.glob "socket.SOL_SOCKET"), (W.glob "socket.SO_REUSEADDR"), (W.int 1)]; gives ()
theorem tcpBind_only : Only (fun a s R => TcpBindIs W a s (Ret R) (Err R)) (tcpBind W) := by same_p tcpBind TcpBindIs [reuseAddress_is, reusePort_is]
/-- `listen(request_queue_size)` of the socket -/
def TcpActivateIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after c := W.attr "socket" self; after n1 := W.attr "request_queue_size" self; then! W.call "_.listen(_)" [c, n1]; gives ()
theorem tcpActivate_only : Only (fun a s R => TcpActivateIs W a s (Ret R) (Err R)) (tcpActivate W) := by same_p tcpActivate TcpActivateIs []
/-- `close()` of the socket -/
def TcpServerCloseIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after c := W.attr "socket" self; then! W.call "_.close()" [c]; gives ()
theorem tcpServerClose_only : Only (fun a s R => TcpServerCloseIs W a s (Ret R) (Err R)) (tcpServerClose W) := by same_p tcpServerClose TcpServerCloseIs []
/-- `fileno()` of the socket -/
def TcpFilenoIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after c := W.attr "socket" self; Go h (W.call "_.fileno()" [c]) s k
theorem tcpFileno_only : Only (fun a s R => TcpFilenoIs W a s (Ret R) (Err R)) (tcpFileno W) := by same_p tcpFileno TcpFilenoIs []
/-- `accept()` of the socket -/
def TcpGetRequestIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after c := W.attr "socket" self; Go h (W.call "_.accept()" [c]) s k
theorem tcpGetRequest_only : Only (fun a s R => TcpGetRequestIs W a s (Ret R) (Err R)) (tcpGetRequest W) := by same_p tcpGetRequest TcpGetRequestIs []
/-- `shutdown(SHUT_WR)` of the request, where an OSError is ignored, and then `close_request(request)`. After another exception it is not closed. -/
def TcpShutdownRequestIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let request := a.2
  let k := fun u (s : U) => (
    then! W.call "_.close_request(_)" [self, request]; gives () : Prop)
  let h := fun (e : O) (s : U) => (
    if W.isExc "OSError" e = true then
      gives ()
    else h e s : Prop)
  then! W.call "_.shutdown(_)" [request, (W.glob "socket.SHUT_WR")]; gives ()
theorem tcpShutdownRequest_only : Only (fun a s R => TcpShutdownRequestIs W a s (Ret R) (Err R)) (tcpShutdownRequest W) := by same_p tcpShutdownRequest TcpShutdownRequestIs []
/-- `close()` of the request -/
def TcpCloseRequestIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let request := a.2
  then! W.call "_.close()" [request]; gives ()
theorem tcpCloseRequest_only : Only (fun a s R => TcpCloseRequestIs W a s (Ret R) (Err R)) (tcpCloseRequest W) := by same_p tcpCloseRequest TcpCloseRequestIs []
/-- `recvfrom(max_packet_size)` of the socket, unpacked into the data and the address; the result is the pair of the pair of the data and the socket, which is read again, and the address. -/
def UdpGetRequestIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  after c := W.attr "socket" self; after m := W.attr "max_packet_size" self; after x := W.call "_.recvfrom(_)" [c, m]; after p := W.pair x; after c := W.attr "socket" self;
  gives (W.tup [W.tup [p.1, c], p.2])
theorem udpGetRequest_only : Only (fun a s R => UdpGetRequestIs W a s (Ret R) (Err R)) (udpGetRequest W) := by same_p udpGetRequest UdpGetRequestIs []
/-- None; no step is made. The body is constant. -/
def UdpActivateIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  gives W.none
theorem udpActivate_only : Only (fun a s R => UdpActivateIs W a s (Ret R) (Err R)) (udpActivate W) := by same_p udpActivate UdpActivateIs []
/-- `close_request(request)` -/
def UdpShutdownRequestIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let request := a.2
  then! W.call "_.close_request(_)" [self, request]; gives ()
theorem udpShutdownRequest_only : Only (fun a s R => UdpShutdownRequestIs W a s (Ret R) (Err R)) (udpShutdownRequest W) := by same_p udpShutdownRequest UdpShutdownRequestIs []
/-- None, whatever the request is; no step is made. The body is constant. -/
def UdpCloseRequestIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let request := a.2
  gives W.none
theorem udpCloseRequest_only : Only (fun a s R => UdpCloseRequestIs W a s (Ret R) (Err R)) (udpCloseRequest W) := by same_p udpCloseRequest UdpCloseRequestIs []
end
end PyLean.CoreLibs.SockServMod
