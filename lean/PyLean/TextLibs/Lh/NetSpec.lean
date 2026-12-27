import PyLean.TextLibs.Lh.Net

/-! What the handlers of Lib/logging/handlers.py that send records away do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Lh

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg
open PyLean.TextLibs.Op (fmt join RaiseF OneOf)
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries cs tries_congr)

section
variable {U O : Type} (W : World U O)

/-! ### SocketHandler and DatagramHandler -/

/-- What `logging.Handler` does at its start, and nine attributes. `address` is the pair of `host` and `port`, or `host` alone (a path) if `port` is None. There is no socket yet, `closeOnError` is False, there is no time of a next attempt, and the times of waiting are 1.0, at most
30.0, by the factor 2.0. -/
def SockInitIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, host, port) := a
  then! W.call "logging.Handler.__init__(_)" [self]; put "host" self host; put "port" self port; put "address" self (if W.isNone port = true then host else W.tup [host, port]); put "sock" self W.none; put "closeOnError" self (W.bool false);
  put "retryTime" self W.none; put "retryStart" self (W.glob "1.0"); put "retryMax" self (W.glob "30.0"); put "retryFactor" self (W.glob "2.0"); gives ()
theorem sockInit_only : Only (fun a s R => SockInitIs W a s (Ret R) (Err R)) (sockInit W) := by same SockInitIs sockInit []
/-- With a port: what `socket.create_connection` gives for the address and the timeout (1 if none is given). Without: a new Unix stream socket with that timeout, connected to the address; after an OSError of the connection it is closed, and the exception goes on. An exception of the
closing comes in its place; any other exception leaves the socket open. -/
def MakeSocketIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, t) := a
  after p := W.attr "port" self; if W.isNone p = false then after x := W.attr "address" self; Go h (W.call "socket.create_connection(_, timeout=_)" [x, t.getD (W.int 1)]) s k else
  after r := W.call "socket.socket(_, _)" [W.glob "socket.AF_UNIX", W.glob "socket.SOCK_STREAM"]; then! W.call "_.settimeout(_)" [r, t.getD (W.int 1)];
  let bad := Exc W "OSError" (fun e s => then! W.call "_.close()" [r]; h e s) h
  Go bad (W.attr "address" self) s fun x s => Go bad (W.call "_.connect(_)" [r, x]) s fun _ s => gives r
theorem makeSocket_only : Only (fun a s R => MakeSocketIs W a s (Ret R) (Err R)) (makeSocket W) := by same MakeSocketIs makeSocket []
/-- A failed attempt: the time to wait is `retryStart` if no time was set for a next attempt; else the last one times `retryFactor`, and `retryMax` if that is more. The next attempt is at the time of this one and the time to wait. -/
def BackOffIs (h : O → U → Prop) (self now : O) (s : U) (k : U → Prop) : Prop :=
  let next (s : U) : Prop := after p := W.attr "retryPeriod" self; after t := W.call "_ + _" [now, p]; put "retryTime" self t; k s
  after t := W.attr "retryTime" self; if W.isNone t = true then (after p := W.attr "retryStart" self; put "retryPeriod" self p; next s) else
  after p := W.attr "retryPeriod" self; after f := W.attr "retryFactor" self; after p := W.call "_ * _" [p, f]; put "retryPeriod" self p; after p := W.attr "retryPeriod" self; after m := W.attr "retryMax" self;
  after b := W.test "_ > _" [p, m]; if b = true then (after m := W.attr "retryMax" self; put "retryPeriod" self m; next s) else next s
theorem backOff_is {h : O → U → Prop} {self now : O} {s : U} {k : Unit → U → Prop} : Tries (backOff W self now s) k h ↔ BackOffIs W h self now s (k ()) := by unfold backOff BackOffIs; push []
/-- Before `retryTime` nothing happens, and the handler stays without a socket. At or after it, or if there is none, `makeSocket` is asked: its socket is `sock`, and there is no `retryTime` any more. After an OSError of it the time of the next attempt is set. -/
def CreateSocketIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after now := W.call "time.time()" [];
  let go (s : U) : Prop :=
    let bad := Exc W "OSError" (fun _ s => BackOffIs W h self now s (k ())) h
    Go bad (W.call "_.makeSocket()" [self]) s fun x s => Go bad (W.setattr "sock" self x) s fun _ s => Go bad (W.setattr "retryTime" self W.none) s k
  after t := W.attr "retryTime" self; if W.isNone t = true then go s else after t := W.attr "retryTime" self; after b := W.test "_ >= _" [now, t]; if b = true then go s else gives ()
theorem createSocket_only : Only (fun a s R => CreateSocketIs W a s (Ret R) (Err R)) (createSocket W) := by same CreateSocketIs createSocket [backOff_is]
/-- Without a socket `createSocket` is called. If there is still none, nothing is sent and nothing is said: the record is lost. Else all of the data is sent; after an OSError of it the socket is closed, the handler has none, and the data is lost too. -/
def SockSendIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, data) := a
  let go (s : U) : Prop := after x := W.attr "sock" self; after b := W.truth x; if b = true then
      let bad := Exc W "OSError" (fun _ s => after x := W.attr "sock" self; then! W.call "_.close()" [x]; put "sock" self W.none; gives ()) h
      Go bad (W.attr "sock" self) s fun x s => Go bad (W.call "_.sendall(_)" [x, data]) s fun _ s => gives ()
    else gives ()
  after x := W.attr "sock" self; if W.isNone x = true then (then! W.call "_.createSocket()" [self]; go s) else go s
theorem sockSend_only : Only (fun a s R => SockSendIs W a s (Ret R) (Err R)) (sockSend W) := by same SockSendIs sockSend []
/-- With a true `exc_info` the record is formatted, for the text of the traceback that this leaves in it. Then a new dict of the attributes of the record, with the merged message as `msg`, None as `args` and `exc_info`, and no `message`, is pickled by protocol 1. Before it goes its
length in four bytes, the highest first. The record itself keeps its message and arguments. -/
def MakePickleIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, r) := a
  let go (s : U) : Prop := after d := W.attr "__dict__" r; after d := W.call "dict(_)" [d]; after m := W.call "_.getMessage()" [r]; then! W.call "_[_] = _" [d, W.s "msg", m]; then! W.call "_[_] = _" [d, W.s "args", W.none]; then! W.call "_[_] = _" [d, W.s "exc_info", W.none];
    then! W.call "_.pop(_, _)" [d, W.s "message", W.none]; after t := W.call "pickle.dumps(_, _)" [d, W.int 1]; after n := W.num "len(_)" [t]; after n := W.call "struct.pack(_, _)" [W.s ">L", W.int n]; Go h (W.call "_ + _" [n, t]) s k
  after e := W.attr "exc_info" r; after b := W.truth e; if b = true then (then! W.call "_.format(_)" [self, r]; go s) else go s
theorem makePickle_only : Only (fun a s R => MakePickleIs W a s (Ret R) (Err R)) (makePickle W) := by same MakePickleIs makePickle []
/-- With a true `closeOnError` and a true socket: the socket is closed and the handler has none, and nothing is said of the error. Else what `logging.Handler` does with an error. -/
def SockErrorIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, r) := a
  let say (s : U) : Prop := then! W.call "logging.Handler.handleError(_, _)" [self, r]; gives ()
  after c := W.attr "closeOnError" self; after b := W.truth c; if b = true then
    after x := W.attr "sock" self; after b := W.truth x; if b = true then (after x := W.attr "sock" self; then! W.call "_.close()" [x]; put "sock" self W.none; gives ()) else say s
  else say s
theorem sockError_only : Only (fun a s R => SockErrorIs W a s (Ret R) (Err R)) (sockError W) := by same SockErrorIs sockError []
/-- What `makePickle` gives for the record is sent by `send`. An Exception of the two goes to `handleError` with the record. -/
def SockEmitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let bad := Exc W "Exception" (fun _ s => then! W.call "_.handleError(_)" [a.1, a.2]; gives ()) h
  Go bad (W.call "_.makePickle(_)" [a.1, a.2]) s fun t s => Go bad (W.call "_.send(_)" [a.1, t]) s fun _ s => gives ()
theorem sockEmit_only : Only (fun a s R => SockEmitIs W a s (Ret R) (Err R)) (sockEmit W) := by same SockEmitIs sockEmit []
/-- Under the lock of the handler: a true socket is taken out of the handler and closed, then what `logging.Handler` does at the end. After an exception of the closing that is not done, but the handler has no socket and the lock is given back. The attribute is `sock` for
SocketHandler and `socket` for SysLogHandler. -/
def CloseSockIs (n : String) (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.attr "lock" self; Within W h l s k fun _ s k h =>
    let last (s : U) : Prop := then! W.call "logging.Handler.close(_)" [self]; gives ()
    after x := W.attr n self; after b := W.truth x; if b = true then (put n self W.none; then! W.call "_.close()" [x]; last s) else last s
theorem closeSock_only (n : String) : Only (fun a s R => CloseSockIs W n a s (Ret R) (Err R)) (closeSock W n) := by same CloseSockIs closeSock []
/-- What SocketHandler does at its start with the host and the port, and `closeOnError` False -/
def DgramInitIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "SocketHandler.__init__(_, _, _)" [a.1, a.2.1, a.2.2]; put "closeOnError" a.1 (W.bool false); gives ()
theorem dgramInit_only : Only (fun a s R => DgramInitIs W a s (Ret R) (Err R)) (dgramInit W) := by same DgramInitIs dgramInit []
/-- A new datagram socket that is not connected: of the family AF_UNIX without a port, else of AF_INET (so never of AF_INET6) -/
def DgramSocketIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.attr "port" self; Go h (W.call "socket.socket(_, _)" [if W.isNone p = true then W.glob "socket.AF_UNIX" else W.glob "socket.AF_INET", W.glob "socket.SOCK_DGRAM"]) s k
theorem dgramSocket_only : Only (fun a s R => DgramSocketIs W a s (Ret R) (Err R)) (dgramSocket W) := by same DgramSocketIs dgramSocket []
/-- Without a socket `createSocket` is called. Then the data is sent with `sendto` to the address, by what is `sock` then; it is not looked at whether that is still None. An exception goes on, and the socket stays. -/
def DgramSendIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, data) := a
  let go (s : U) : Prop := after x := W.attr "sock" self; after t := W.attr "address" self; then! W.call "_.sendto(_, _)" [x, data, t]; gives ()
  after x := W.attr "sock" self; if W.isNone x = true then (then! W.call "_.createSocket()" [self]; go s) else go s
theorem dgramSend_only : Only (fun a s R => DgramSendIs W a s (Ret R) (Err R)) (dgramSend W) := by same DgramSendIs dgramSend []

/-! ### SysLogHandler -/

/-- What `logging.Handler` does at its start; the address (`localhost` and 514 if none is given), the facility (1, which is `user`), the type of the socket and the timeout; no socket yet. Then `createSocket` is called: `socket.gaierror` of it is taken, any other exception goes on. -/
def SysInitIs (a : O × SysArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, a) := a
  then! W.call "logging.Handler.__init__(_)" [self]; put "address" self (a.address.getD (W.tup [W.s "localhost", W.int 514])); put "facility" self (a.facility.getD (W.int 1)); put "socktype" self (a.socktype.getD W.none);
  put "timeout" self (a.timeout.getD W.none); put "socket" self W.none; Go (Exc W "socket.gaierror" (fun _ s => gives ()) h) (W.call "_.createSocket()" [self]) s fun _ s => gives ()
theorem sysInit_only : Only (fun a s R => SysInitIs W a s (Ret R) (Err R)) (sysInit W) := by same SysInitIs sysInit []
/-- A new Unix socket of the type is `socket`, and is connected to the address; then `socktype` is that type. After an OSError of these two `socket` is closed, and `bad` comes. -/
def TryTypeIs (h : O → U → Prop) (self address t : O) (s : U) (k : U → Prop) (bad : O → U → Prop) : Prop :=
  after x := W.call "socket.socket(_, _)" [W.glob "socket.AF_UNIX", t]; put "socket" self x;
  let bad := Exc W "OSError" (fun e s => after x := W.attr "socket" self; then! W.call "_.close()" [x]; bad e s) h
  Go bad (W.attr "socket" self) s fun x s => Go bad (W.call "_.connect(_)" [x, address]) s fun _ s => Go bad (W.setattr "socktype" self t) s fun _ s => k s
theorem tryType_is {h : O → U → Prop} {self a t : O} {bad : O → M U O Unit} {s : U} {k : Unit → U → Prop} : Tries (tryType W self a t bad s) k h ↔ TryTypeIs W h self a t s (k ()) fun e s => Tries (bad e s) k h := by unfold tryType TryTypeIs; push []
/-- The type that the program gave, or datagrams if it gave none. If the connection fails with OSError: with a type of the program (`socktype` is looked at again) the exception goes on; else a stream is tried, and an OSError of that goes on. The socket that failed is closed, but
stays in `socket`. -/
def ConnectUnixIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, x) := a
  after t := W.attr "socktype" self; TryTypeIs W h self x (if W.isNone t = true then W.glob "socket.SOCK_DGRAM" else t) s (k ()) fun e s =>
    after t := W.attr "socktype" self; if W.isNone t = false then h e s else TryTypeIs W h self x (W.glob "socket.SOCK_STREAM") s (k ()) h
theorem connectUnix_only : Only (fun a s R => ConnectUnixIs W a s (Ret R) (Err R)) (connectUnix W) := by same ConnectUnixIs connectUnix [tryType_is]
/-- One address: a new socket; the timeout, if it is true; a connection, only for a stream. After an OSError the socket, if there is one, is closed, and the exception is kept for the end. -/
def TryAddressIs (h : O → U → Prop) (self af t proto sa : O) (s : U) (k : O ⊕ O → U → Prop) : Prop :=
  Go (Exc W "OSError" (fun e s => gives (.inl e)) h) (W.call "socket.socket(_, _, _)" [af, t, proto]) s fun x s =>
  let bad := Exc W "OSError" (fun e s => then! W.call "_.close()" [x]; gives (.inl e)) h
  let conn (s : U) : Prop := Go bad (W.test "_ == _" [t, W.glob "socket.SOCK_STREAM"]) s fun b s => if b = true then Go bad (W.call "_.connect(_)" [x, sa]) s fun _ s => gives (.inr x) else gives (.inr x)
  Go bad (W.attr "timeout" self) s fun y s => Go bad (W.truth y) s fun b s => if b = true then Go bad (W.attr "timeout" self) s fun y s => Go bad (W.call "_.settimeout(_)" [x, y]) s fun _ s => conn s else conn s
theorem tryAddress_is {h : O → U → Prop} {self af t p sa : O} {s : U} {k : O ⊕ O → U → Prop} : Tries (tryAddress W self af t p sa s) k h ↔ TryAddressIs W h self af t p sa s k := by
  unfold tryAddress TryAddressIs; push []
/-- The addresses in their order up to the first that gives a socket: that socket and its type. If none does, the exception of the last one; nothing if there was no address. An address of another number of parts than five is ValueError. -/
def AddressesIs (h : O → U → Prop) (n : Nat) (self ress t : O) (s : U) (k : Option (O ⊕ O) × O → U → Prop) : Prop :=
  after it := W.call "iter(_)" [ress]; While W h (fun (b : Option (O ⊕ O) × O) s (k : (Option (O ⊕ O) × O) ⊕ (Option (O ⊕ O) × O) → U → Prop) =>
    after r := W.next it; match r with
    | none => gives (.inr b)
    | some r => after l := W.items r; match l with
      | [af, t, p, _, sa] => TryAddressIs W h self af t p sa s fun r s => match r with
        | .inl e => gives (.inl (some (.inl e), t))
        | .inr x => gives (.inr (some (.inr x), t))
      | l => raises "ValueError" (if l.length < 5 then cs "not enough values to unpack (expected 5, got " ++ addresses.digits l.length ++ cs ")" else cs "too many values to unpack (expected 5, got " ++ addresses.digits l.length ++ cs ")")) n (none, t) s k
theorem addresses_is {h : O → U → Prop} {n : Nat} {self r t : O} {s : U} {k : Option (O ⊕ O) × O → U → Prop} : Tries (addresses W n self r t s) k h ↔ AddressesIs W h n self r t s k := by
  unfold addresses AddressesIs; push []; nx
  symm; apply while_iff; intro b s k
  push []; nx; rename_i r s
  cases r with
  | none => push []
  | some r =>
    push []; nx; rename_i l s
    rcases l with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, l⟩⟩⟩⟩⟩⟩
    case cons.cons.cons.cons.cons.nil =>
      dsimp only; rw [tries_bind, ← tryAddress_is]; nx; rename_i r s; cases r <;> push []
    all_goals push []
/-- A text is the path of a Unix socket: `unixsocket` is True, and `_connect_unixsocket` is called with it, where an OSError is taken. Any other address is a pair: `unixsocket` is False; the type is that of the program, or datagrams; `socket.getaddrinfo` is asked for it. An empty answer
is OSError with its own text. The first address that gives a socket is taken: `socket` and `socktype` are set; if none does, the last exception goes on and the two are not touched. An answer that is true and has no address, which `socket.getaddrinfo` does not give, is UnboundLocalError. -/
def SysCreateIs (n : Nat) (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after a := W.attr "address" self; after t := W.attr "socktype" self; after b := W.test "isinstance(_, str)" [a]; if b = true then
    put "unixsocket" self (W.bool true); Go (Exc W "OSError" (fun _ s => gives ()) h) (W.call "_._connect_unixsocket(_)" [self, a]) s fun _ s => gives ()
  else
    put "unixsocket" self (W.bool false); let t := if W.isNone t = true then W.glob "socket.SOCK_DGRAM" else t
    after p := W.pair a; after l := W.call "socket.getaddrinfo(_, _, _, _)" [p.1, p.2, W.int 0, t]; after b := W.truth l; if b = false then raises "OSError" (cs "getaddrinfo returns an empty list") else
    AddressesIs W h n self l t s fun r s => match r.1 with
      | none => raises "UnboundLocalError" (cs "cannot access local variable 'err' where it is not associated with a value")
      | some (.inl e) => h e s
      | some (.inr x) => put "socket" self x; put "socktype" self r.2; gives ()
theorem sysCreate_only (n : Nat) : Only (fun a s R => SysCreateIs W n a s (Ret R) (Err R)) (sysCreate W n) := by
  same SysCreateIs sysCreate []
  repeat' (first | with_reducible rfl | (rw [← addresses_is]; nx; rename_i r s; rcases r with ⟨_ | e | x, t⟩ <;> push []) | nx | split)
/-- A name of a facility or of a priority is looked up in `facility_names` and `priority_names`, where one that is not there is an exception of the lookup; anything else is taken as it is. The result is the facility times eight (`<< 3`) or'ed with the priority. -/
def EncodePriorityIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, f, p) := a
  let last (f p : O) (s : U) : Prop := after f := W.call "_ << _" [f, W.int 3]; Go h (W.call "_ | _" [f, p]) s k
  let prio (f : O) (s : U) : Prop := after b := W.test "isinstance(_, str)" [p]; if b = true then after m := W.attr "priority_names" self; after p := W.call "_[_]" [m, p]; last f p s else last f p s
  after b := W.test "isinstance(_, str)" [f]; if b = true then after m := W.attr "facility_names" self; after f := W.call "_[_]" [m, f]; prio f s else prio f s
theorem encodePriority_only : Only (fun a s R => EncodePriorityIs W a s (Ret R) (Err R)) (encodePriority W) := by same EncodePriorityIs encodePriority []
/-- What `priority_map` has for the name of the level, else `warning` -/
def MapPriorityIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after m := W.attr "priority_map" a.1; Go h (W.call "_.get(_, _)" [m, a.2, W.s "warning"]) s k
theorem mapPriority_only : Only (fun a s R => MapPriorityIs W a s (Ret R) (Err R)) (mapPriority W) := by same MapPriorityIs mapPriority []
/-- `<`, the priority of the facility and the level of the record, `>`, a true `ident`, the formatted record, and, with a true `append_nul`, one NUL; in UTF-8 -/
def SysBytesIs (h : O → U → Prop) (self r : O) (s : U) (k : O → U → Prop) : Prop :=
  let prio (m : O) (s : U) : Prop := after f := W.attr "facility" self; after l := W.attr "levelname" r; after p := W.call "_.mapPriority(_)" [self, l]; after p := W.call "_.encodePriority(_, _)" [self, f, p]; after p := W.call "_ % _" [W.s "<%d>", p];
    after p := W.call "_.encode(_)" [p, W.s "utf-8"]; after m := W.call "_.encode(_)" [m, W.s "utf-8"]; Go h (W.call "_ + _" [p, m]) s k
  let nul (m : O) (s : U) : Prop := after n := W.attr "append_nul" self; after b := W.truth n; if b = true then Go h (W.call "_ += _" [m, W.str [0]]) s prio else prio m s
  after m := W.call "_.format(_)" [self, r]; after i := W.attr "ident" self; after b := W.truth i; if b = true then after i := W.attr "ident" self; Go h (W.call "_ + _" [i, m]) s nul else nul m s
theorem sysBytes_is {h : O → U → Prop} {self r : O} {s : U} {k : O → U → Prop} : Tries (sysBytes W self r s) k h ↔ SysBytesIs W h self r s k := by unfold sysBytes SysBytesIs; push [fmt]
/-- Without a true socket `createSocket` is called. A Unix socket: `send`; after an OSError the socket is closed, a new one is connected to the address, and the bytes are sent once more. Else, for datagrams, `sendto` with the address; for any other type `sendall`. -/
def SysSendIs (h : O → U → Prop) (self m : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let go (s : U) : Prop := after u := W.attr "unixsocket" self; after b := W.truth u; if b = true then
      let bad := Exc W "OSError" (fun _ s => after x := W.attr "socket" self; then! W.call "_.close()" [x]; after a := W.attr "address" self; then! W.call "_._connect_unixsocket(_)" [self, a]; after x := W.attr "socket" self; then! W.call "_.send(_)" [x, m]; gives ()) h
      Go bad (W.attr "socket" self) s fun x s => Go bad (W.call "_.send(_)" [x, m]) s fun _ s => gives ()
    else after t := W.attr "socktype" self; after b := W.test "_ == _" [t, W.glob "socket.SOCK_DGRAM"]; if b = true then
      after x := W.attr "socket" self; after a := W.attr "address" self; then! W.call "_.sendto(_, _)" [x, m, a]; gives ()
    else after x := W.attr "socket" self; then! W.call "_.sendall(_)" [x, m]; gives ()
  after x := W.attr "socket" self; after b := W.truth x; if b = false then (then! W.call "_.createSocket()" [self]; go s) else go s
theorem sysSend_is {h : O → U → Prop} {self m : O} {s : U} {k : Unit → U → Prop} : Tries (sysSend W self m s) k h ↔ SysSendIs W h self m s k := by unfold sysSend SysSendIs; push []
/-- The bytes of the record are made and sent. An Exception of any step goes to `handleError` with the record. -/
def SysEmitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let bad := Exc W "Exception" (fun _ s => then! W.call "_.handleError(_)" [a.1, a.2]; gives ()) h
  SysBytesIs W bad a.1 a.2 s fun m s => SysSendIs W bad a.1 m s k
theorem sysEmit_only : Only (fun a s R => SysEmitIs W a s (Ret R) (Err R)) (sysEmit W) := by same SysEmitIs sysEmit [sysBytes_is, sysSend_is]

/-! ### SMTPHandler -/

/-- A list or tuple as `mailhost` is the host and the port, else the port is None. A list or tuple as `credentials` is `username` and `password`; else `username` is None, and there is no `password`. One text as `toaddrs` becomes a list of it. The rest is kept as it is given; the
timeout is 5.0 if none is. -/
def MailInitIs (a : O × MailArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, a) := a
  then! W.call "logging.Handler.__init__(_)" [self];
  let last (s : U) : Prop := put "fromaddr" self a.fromaddr; after b := W.test "isinstance(_, str)" [a.toaddrs]; put "toaddrs" self (if b = true then W.lst [a.toaddrs] else a.toaddrs); put "subject" self a.subject;
    put "secure" self (a.secure.getD W.none); put "timeout" self (a.timeout.getD (W.glob "5.0")); gives ()
  let host (p : O × O) (s : U) : Prop := put "mailhost" self p.1; put "mailport" self p.2; after b := W.test "isinstance(_, (list, tuple))" [a.credentials.getD W.none];
    if b = true then after p := W.pair (a.credentials.getD W.none); put "username" self p.1; put "password" self p.2; last s else put "username" self W.none; last s
  after b := W.test "isinstance(_, (list, tuple))" [a.mailhost]; if b = true then Go h (W.pair a.mailhost) s host else host (a.mailhost, W.none) s
theorem mailInit_only : Only (fun a s R => MailInitIs W a s (Ret R) (Err R)) (mailInit W) := by same MailInitIs mailInit []
/-- The attribute of the handler; the record is not looked at. -/
def AttrOfIs (n : String) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr n a.1) s k
theorem attrOf_only (n : String) : Only (fun a s R => AttrOfIs W n a s (Ret R) (Err R)) (attrOf W n) := by same AttrOfIs attrOf []
/-- The item of `secure`, None if there is no such item (IndexError) -/
def SecureAtIs (h : O → U → Prop) (self : O) (i : Int) (s : U) (k : O → U → Prop) : Prop :=
  let bad := Exc W "IndexError" (fun _ s => gives W.none) h
  Go bad (W.attr "secure" self) s fun x s => Go bad (W.call "_[_]" [x, W.int i]) s k
theorem secureAt_is {h : O → U → Prop} {self : O} {i : Int} {s : U} {k : O → U → Prop} : Tries (secureAt W self i s) k h ↔ SecureAtIs W h self i s k := by unfold secureAt SecureAtIs; push []
/-- Without a true `username` nothing. If `secure` is not None, TLS comes first: a context with the second item of `secure` as the certificate and the first as the key, `ehlo`, `starttls`, `ehlo`. Then the login. -/
def MailLoginIs (h : O → U → Prop) (self x : O) (s : U) (k : U → Prop) : Prop :=
  let login (s : U) : Prop := after u := W.attr "username" self; after p := W.attr "password" self; then! W.call "_.login(_, _)" [x, u, p]; k s
  after u := W.attr "username" self; after b := W.truth u; if b = true then
    after c := W.attr "secure" self; if W.isNone c = false then
      (then! W.call "import ssl" []; SecureAtIs W h self 0 s fun key s => SecureAtIs W h self 1 s fun cert s => after c := W.call "ssl._create_stdlib_context(certfile=_, keyfile=_)" [cert, key];
       then! W.call "_.ehlo()" [x]; then! W.call "_.starttls(context=_)" [x, c]; then! W.call "_.ehlo()" [x]; login s)
    else login s
  else k s
theorem mailLogin_is {h : O → U → Prop} {self x : O} {s : U} {k : Unit → U → Prop} : Tries (mailLogin W self x s) k h ↔ MailLoginIs W h self x s (k ()) := by unfold mailLogin MailLoginIs; push [secureAt_is]
/-- A connection to the host, with the port, or `smtplib.SMTP_PORT` for a false one, and the timeout. Then a message from `fromaddr` to all of `toaddrs`, joined by commas, with what `getSubject` gives, the local time and the formatted record; the login; the message is sent, and `quit`.
An Exception of any step goes to `handleError` with the record; the connection is not closed by the handler then. -/
def MailEmitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, r) := a
  let h := Exc W "Exception" (fun _ s => then! W.call "_.handleError(_)" [self, r]; gives ()) h
  then! W.call "import smtplib" []; then! W.call "from email.message import EmailMessage" []; then! W.call "import email.utils" []; after p := W.attr "mailport" self; after b := W.truth p; after o := W.attr "mailhost" self; after t := W.attr "timeout" self;
  after x := W.call "smtplib.SMTP(_, _, timeout=_)" [o, if b = false then W.glob "smtplib.SMTP_PORT" else p, t]; after m := W.call "EmailMessage()" []; after v := W.attr "fromaddr" self; then! W.call "_[_] = _" [m, W.s "From", v];
  after v := W.attr "toaddrs" self; after v := W.call "_.join(_)" [W.s ",", v]; then! W.call "_[_] = _" [m, W.s "To", v]; after v := W.call "_.getSubject(_)" [self, r]; then! W.call "_[_] = _" [m, W.s "Subject", v];
  after v := W.call "email.utils.localtime()" []; then! W.call "_[_] = _" [m, W.s "Date", v]; after v := W.call "_.format(_)" [self, r]; then! W.call "_.set_content(_)" [m, v];
  MailLoginIs W h self x s fun s => then! W.call "_.send_message(_)" [x, m]; then! W.call "_.quit()" [x]; gives ()
theorem mailEmit_only : Only (fun a s R => MailEmitIs W a s (Ret R) (Err R)) (mailEmit W) := by same MailEmitIs mailEmit [mailSend, mailLogin_is]

/-! ### NTEventLogHandler -/

/-- An ImportError ends the block with the value `d`. -/
abbrev Keep (h : O → U → Prop) (d : O) (k : O → U → Prop) : O → U → Prop := Exc W "ImportError" (fun _ s => k d s) h
theorem orKeep_is {h : O → U → Prop} {d : O} {m : M U O O} {f : O → M U O O} {s : U} {k : O → U → Prop} : Tries (orKeep W d m f s) k h ↔ Tries (m s) (fun x s => Tries (f x s) k h) (Keep W h d k) := by unfold orKeep; push []
/-- The file `win32service.pyd` in the directory above that of `win32evtlogutil`. An ImportError ends this with the value that `dllname` has then: the one that was given if `win32evtlogutil` cannot be imported, and the first or second result of `os.path.split`
for an ImportError of a later step. -/
def ServiceDllIs (h : O → U → Prop) (d : O) (s : U) (k : O → U → Prop) : Prop :=
  Go (Keep W h d k) (W.call "import win32evtlogutil" []) s fun _ s => Go (Keep W h d k) (W.attr "__file__" (W.glob "win32evtlogutil")) s fun f s => Go (Keep W h d k) (W.call "os.path.split(_)" [f]) s fun p s =>
  Go (Keep W h p k) (W.call "_[_]" [p, W.int 0]) s fun x s => Go (Keep W h p k) (W.call "os.path.split(_)" [x]) s fun q s =>
  Go (Keep W h q k) (W.call "_[_]" [q, W.int 0]) s fun x s => Go (Keep W h q k) (W.call "os.path.join(_, _)" [x, W.s "win32service.pyd"]) s k
theorem serviceDll_is {h : O → U → Prop} {d : O} {s : U} {k : O → U → Prop} : Tries (serviceDll W d s) k h ↔ ServiceDllIs W h d s k := by unfold serviceDll ServiceDllIs; push [orKeep_is, Keep]
/-- `_winapi` is imported, so where it is not there the start is ImportError. The names are kept, with `Application` as the type of the log if none is given and the dll of pywin32 if a false one is; the source is added to the registry, where PermissionError is taken. An event is an
error if its level is not one of the five of the module; DEBUG and INFO are informations, WARNING is a warning, ERROR and CRITICAL are errors. -/
def NtInitIs (a : O × O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, app, dll, log) := a
  let log := log.getD (W.s "Application")
  let go (d : O) (s : U) : Prop := put "dllname" self d; put "logtype" self log;
    let last (s : U) : Prop := put "deftype" self (W.glob "_winapi.EVENTLOG_ERROR_TYPE"); put "typemap" self (W.clo "{10: _, 20: _, 30: _, 40: _, 50: _}" [W.glob "_winapi.EVENTLOG_INFORMATION_TYPE", W.glob "_winapi.EVENTLOG_INFORMATION_TYPE",
      W.glob "_winapi.EVENTLOG_WARNING_TYPE", W.glob "_winapi.EVENTLOG_ERROR_TYPE", W.glob "_winapi.EVENTLOG_ERROR_TYPE"]); gives ()
    Go (Exc W "PermissionError" (fun _ s => last s) h) (W.call "_._add_source_to_registry(_, _, _)" [self, app, d, log]) s fun _ s => last s
  then! W.call "logging.Handler.__init__(_)" [self]; then! W.call "import _winapi" []; put "_winapi" self (W.glob "_winapi"); put "appname" self app; after b := W.truth (dll.getD W.none); if b = false then ServiceDllIs W h (dll.getD W.none) s go else go (dll.getD W.none) s
theorem ntInit_only : Only (fun a s R => NtInitIs W a s (Ret R) (Err R)) (ntInit W) := by same NtInitIs ntInit [serviceDll_is]
/-- The key of the application under the type of the log is made and closed at the end in any case. In it `EventMessageFile` is the dll, only if that is true, and `TypesSupported` is 7. -/
def AddSourceIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (app, dll, log) := a
  then! W.call "import winreg" []; after l := W.text log; after p := W.text app; after c := W.call "winreg.CreateKey(_, _)" [W.glob "winreg.HKEY_LOCAL_MACHINE", W.str (cs "SYSTEM\\CurrentControlSet\\Services\\EventLog\\" ++ l ++ cs "\\" ++ p)];
  Within W h c s k fun key s k h =>
    let last (s : U) : Prop := then! W.call "winreg.SetValueEx(_, _, _, _, _)" [key, W.s "TypesSupported", W.int 0, W.glob "winreg.REG_DWORD", W.int 7]; gives ()
    after b := W.truth dll; if b = true then (then! W.call "winreg.SetValueEx(_, _, _, _, _)" [key, W.s "EventMessageFile", W.int 0, W.glob "winreg.REG_EXPAND_SZ", dll]; last s) else last s
theorem addSource_only : Only (fun a s R => AddSourceIs W a s (Ret R) (Err R)) (addSource W) := by same AddSourceIs addSource []
/-- The int, whatever the handler and the record are; nothing is looked at, and nothing changes. -/
def ConstIntIs (i : Int) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := gives (W.int i)
theorem constInt_only (i : Int) : Only (fun a s R => ConstIntIs W i a s (Ret R) (Err R)) (constInt W i) := by same ConstIntIs constInt []
/-- What `typemap` has for `levelno` of the record, else `deftype` -/
def EventTypeIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after m := W.attr "typemap" a.1; after l := W.attr "levelno" a.2; after d := W.attr "deftype" a.1; Go h (W.call "_.get(_, _)" [m, l, d]) s k
theorem eventType_only : Only (fun a s R => EventTypeIs W a s (Ret R) (Err R)) (eventType W) := by same EventTypeIs eventType []
/-- The id, the category, the type and the text of the event are asked for in this order; then the source is registered, the event is reported, and the source is given back, also after an exception of the report. An Exception of any step goes to `handleError` with the record. -/
def NtEmitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, r) := a
  let h := Exc W "Exception" (fun _ s => then! W.call "_.handleError(_)" [self, r]; gives ()) h
  after i := W.call "_.getMessageID(_)" [self, r]; after c := W.call "_.getEventCategory(_)" [self, r]; after t := W.call "_.getEventType(_)" [self, r]; after m := W.call "_.format(_)" [self, r]; after w := W.attr "_winapi" self; after p := W.attr "appname" self;
  after x := W.call "_.RegisterEventSource(_, _)" [w, W.none, p];
  let back (k : U → Prop) (s : U) : Prop := after w := W.attr "_winapi" self; then! W.call "_.DeregisterEventSource(_)" [w, x]; k s
  let bad (e : O) (s : U) : Prop := back (fun s => h e s) s
  Go bad (W.attr "_winapi" self) s fun w s => Go bad (W.call "_.ReportEvent(_, _, _, _, _)" [w, x, t, c, i, m]) s fun _ s => back (fun s => gives ()) s
theorem ntEmit_only : Only (fun a s R => NtEmitIs W a s (Ret R) (Err R)) (ntEmit W) := by same NtEmitIs ntEmit []
/-- Only what `logging.Handler` does at the end; the source stays in the registry. -/
def NtCloseIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "logging.Handler.close(_)" [a]; gives ()
theorem ntClose_only : Only (fun a s R => NtCloseIs W a s (Ret R) (Err R)) (ntClose W) := by same NtCloseIs ntClose []

/-! ### HTTPHandler -/

/-- The method in capitals is GET or POST, else ValueError; a context without a true `secure` is ValueError too; the handler has none of the six attributes then. Else they are what was given, with the method in capitals. -/
def HttpInitIs (a : O × HttpArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, a) := a
  then! W.call "logging.Handler.__init__(_)" [self]; after m := W.call "_.upper()" [a.method.getD (W.s "GET")]; OneOf W h m ["GET", "POST"] s fun b s => if b = false then raises "ValueError" (cs "method must be GET or POST") else
  after b := W.truth (a.secure.getD (W.bool false)); if b = false ∧ W.isNone (a.context.getD W.none) = false then raises "ValueError" (cs "context parameter only makes sense with secure=True") else
  put "host" self a.host; put "url" self a.url; put "method" self m; put "secure" self (a.secure.getD (W.bool false)); put "credentials" self (a.credentials.getD W.none); put "context" self (a.context.getD W.none); gives ()
theorem httpInit_only : Only (fun a s R => HttpInitIs W a s (Ret R) (Err R)) (httpInit W) := by same HttpInitIs httpInit []
/-- The dict of the attributes of the record itself, no copy; the handler is not looked at. -/
def MapRecordIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "__dict__" a.2) s k
theorem mapRecord_only : Only (fun a s R => MapRecordIs W a s (Ret R) (Err R)) (mapRecord W) := by same MapRecordIs mapRecord []
/-- An HTTPS connection to the host with `context` for a true `secure`, else an HTTP connection -/
def GetConnectionIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "import http.client" []; after b := W.truth a.2.2; if b = true then after c := W.attr "context" a.1; Go h (W.call "http.client.HTTPSConnection(_, context=_)" [a.2.1, c]) s k else Go h (W.call "http.client.HTTPConnection(_)" [a.2.1]) s k
theorem getConnection_only : Only (fun a s R => GetConnectionIs W a s (Ret R) (Err R)) (getConnection W) := by same GetConnectionIs getConnection []
/-- `method` is this text. -/
abbrev MethodIs (h : O → U → Prop) (self : O) (t : String) (s : U) (k : Bool → U → Prop) : Prop := Go h (W.attr "method" self) s fun m s => Go h (W.test "_ == _" [m, W.s t]) s k
/-- For GET: the url, `&` if a `?` is in it, else `?`, and the data. Else the url -/
def HttpUrlIs (h : O → U → Prop) (self u d : O) (s : U) (k : O → U → Prop) : Prop :=
  MethodIs W h self "GET" s fun b s => if b = true then after i := W.num "_.find(_)" [u, W.s "?"]; after t := W.call "_ % _" [W.s "%c%s", W.tup [if 0 ≤ i then W.s "&" else W.s "?", d]]; Go h (W.call "_ + _" [u, t]) s k else gives u
theorem httpUrl_is {h : O → U → Prop} {self u d : O} {s : U} {k : O → U → Prop} : Tries (httpUrl W self u d s) k h ↔ HttpUrlIs W h self u d s k := by unfold httpUrl HttpUrlIs methodIs; push []
/-- For POST the type of a form and the number of characters of the data; with true `credentials` these two, with a colon between them, in base64 as `Basic`. -/
def HttpHeadersIs (h : O → U → Prop) (self c d : O) (s : U) (k : U → Prop) : Prop :=
  let auth (s : U) : Prop := after x := W.attr "credentials" self; after b := W.truth x; if b = true then
      (then! W.call "import base64" []; after x := W.attr "credentials" self; after t := W.call "_ % _" [W.s "%s:%s", x]; after t := W.call "_.encode(_)" [t, W.s "utf-8"]; after t := W.call "base64.b64encode(_)" [t]; after t := W.call "_.strip()" [t];
       after t := W.call "_.decode(_)" [t, W.s "ascii"]; after t := W.call "_ + _" [W.s "Basic ", t]; then! W.call "_.putheader(_, _)" [c, W.s "Authorization", t]; k s)
    else k s
  MethodIs W h self "POST" s fun b s => if b = true then (then! W.call "_.putheader(_, _)" [c, W.s "Content-type", W.s "application/x-www-form-urlencoded"]; after n := W.num "len(_)" [d]; after n := W.call "str(_)" [W.int n];
    then! W.call "_.putheader(_, _)" [c, W.s "Content-length", n]; auth s) else auth s
theorem httpHeaders_is {h : O → U → Prop} {self c d : O} {s : U} {k : Unit → U → Prop} : Tries (httpHeaders W self c d s) k h ↔ HttpHeadersIs W h self c d s (k ()) := by unfold httpHeaders HttpHeadersIs methodIs; push [fmt]
/-- What `getConnection` gives for the host and `secure`; the data is `urlencode` of what `mapLogRecord` gives. One request with `method` and the url (with the data for GET), the headers, for POST the data in UTF-8, and the answer is asked for and not looked at. A host with a colon is
cut before it, and the cut host is not used. An Exception of any step goes to `handleError` with the record; the connection is not closed by the handler. -/
def HttpEmitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, r) := a
  let h := Exc W "Exception" (fun _ s => then! W.call "_.handleError(_)" [self, r]; gives ()) h
  then! W.call "import urllib.parse" []; after o := W.attr "host" self; after x := W.attr "secure" self; after c := W.call "_.getConnection(_, _)" [self, o, x]; after u := W.attr "url" self; after d := W.call "_.mapLogRecord(_)" [self, r];
  after d := W.call "urllib.parse.urlencode(_)" [d]; HttpUrlIs W h self u d s fun u s => after m := W.attr "method" self; then! W.call "_.putrequest(_, _)" [c, m, u];
  let rest (s : U) : Prop := HttpHeadersIs W h self c d s fun s => then! W.call "_.endheaders()" [c]; MethodIs W h self "POST" s fun b s =>
    let last (s : U) : Prop := then! W.call "_.getresponse()" [c]; gives ()
    if b = true then (after t := W.call "_.encode(_)" [d, W.s "utf-8"]; then! W.call "_.send(_)" [c, t]; last s) else last s
  after i := W.num "_.find(_)" [o, W.s ":"]; if 0 ≤ i then (then! W.call "_[:_]" [o, W.int i]; rest s) else rest s
theorem httpEmit_only : Only (fun a s R => HttpEmitIs W a s (Ret R) (Err R)) (httpEmit W) := by same HttpEmitIs httpEmit [httpSend, httpUrl_is, httpHeaders_is, methodIs]
end
end PyLean.TextLibs.Lh
