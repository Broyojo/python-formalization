import PyLean.TextLibs.Lh.Files

/-!
Lib/logging/handlers.py:552-1345, CPython 3.15.2: the handlers that send records away. Sockets, SMTP and HTTP connections, the registry and the event log of Windows, `pickle`, `struct` and the clock are the outside. A constant of a module
(`socket.SOCK_DGRAM`, `_winapi.EVENTLOG_ERROR_TYPE`) is `W.glob` with its name.
-/

namespace PyLean.TextLibs.Lh

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg
open PyLean.TextLibs.Op (fmt join over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

/-! ### SocketHandler and DatagramHandler -/

/-- Lib/logging/handlers.py:565-588 -/
def sockInit : O × O × O → M U O Unit := fun (self, host, port) => do
  do_ W "logging.Handler.__init__(_)" [self]
  W.setattr "host" self host
  W.setattr "port" self port
  W.setattr "address" self (if W.isNone port = true then host else W.tup [host, port])
  W.setattr "sock" self W.none
  W.setattr "closeOnError" self (W.bool false)
  W.setattr "retryTime" self W.none
  W.setattr "retryStart" self (W.glob "1.0")
  W.setattr "retryMax" self (W.glob "30.0")
  W.setattr "retryFactor" self (W.glob "2.0")
/-- Lib/logging/handlers.py:590-605 -/
def makeSocket : O × Option O → M U O O := fun (self, timeout) => do
  let timeout := timeout.getD (W.int 1)
  if W.isNone (← W.attr "port" self) = false then W.call "socket.create_connection(_, timeout=_)" [← W.attr "address" self, timeout]
  else
    let r ← W.call "socket.socket(_, _)" [W.glob "socket.AF_UNIX", W.glob "socket.SOCK_STREAM"]
    do_ W "_.settimeout(_)" [r, timeout]
    tryX (do do_ W "_.connect(_)" [r, ← W.attr "address" self]) (on W "OSError" fun e => do do_ W "_.close()" [r]; raise e)
    return r
/-- Lib/logging/handlers.py:627-633: the attempt failed. -/
def backOff (self now : O) : M U O Unit := do
  if W.isNone (← W.attr "retryTime" self) = true then W.setattr "retryPeriod" self (← W.attr "retryStart" self)
  else
    let p ← W.attr "retryPeriod" self
    W.setattr "retryPeriod" self (← W.call "_ * _" [p, ← W.attr "retryFactor" self])
    let p ← W.attr "retryPeriod" self
    if (← W.test "_ > _" [p, ← W.attr "retryMax" self]) = true then W.setattr "retryPeriod" self (← W.attr "retryMax" self)
  W.setattr "retryTime" self (← W.call "_ + _" [now, ← W.attr "retryPeriod" self])
/-- Lib/logging/handlers.py:607-633 -/
def createSocket : O → M U O Unit := fun self => do
  let now ← W.call "time.time()" []
  let attempt ← if W.isNone (← W.attr "retryTime" self) = true then pure true else do W.test "_ >= _" [now, ← W.attr "retryTime" self]
  if attempt = true then
    tryX (do W.setattr "sock" self (← W.call "_.makeSocket()" [self]); W.setattr "retryTime" self W.none) (on W "OSError" fun _ => backOff W self now)
/-- Lib/logging/handlers.py:635-652 -/
def sockSend : O × O → M U O Unit := fun (self, data) => do
  if W.isNone (← W.attr "sock" self) = true then do_ W "_.createSocket()" [self]
  if (← W.truth (← W.attr "sock" self)) = true then
    tryX (do do_ W "_.sendall(_)" [← W.attr "sock" self, data]) (on W "OSError" fun _ => do
      do_ W "_.close()" [← W.attr "sock" self]
      W.setattr "sock" self W.none)
/-- Lib/logging/handlers.py:654-674 -/
def makePickle : O × O → M U O O := fun (self, record) => do
  if (← W.truth (← W.attr "exc_info" record)) = true then do_ W "_.format(_)" [self, record]
  let d ← W.call "dict(_)" [← W.attr "__dict__" record]
  do_ W "_[_] = _" [d, W.s "msg", ← W.call "_.getMessage()" [record]]
  do_ W "_[_] = _" [d, W.s "args", W.none]
  do_ W "_[_] = _" [d, W.s "exc_info", W.none]
  do_ W "_.pop(_, _)" [d, W.s "message", W.none]
  let t ← W.call "pickle.dumps(_, _)" [d, W.int 1]
  let n ← W.call "struct.pack(_, _)" [W.s ">L", W.int (← W.num "len(_)" [t])]
  W.call "_ + _" [n, t]
/-- Lib/logging/handlers.py:676-688 -/
def sockError : O × O → M U O Unit := fun (self, record) => do
  if (← Lg.andM (do W.truth (← W.attr "closeOnError" self)) (do W.truth (← W.attr "sock" self))) = true then
    do_ W "_.close()" [← W.attr "sock" self]
    W.setattr "sock" self W.none
  else do_ W "logging.Handler.handleError(_, _)" [self, record]
/-- Lib/logging/handlers.py:690-703 -/
def sockEmit : O × O → M U O Unit := fun (self, record) =>
  tryX (do do_ W "_.send(_)" [self, ← W.call "_.makePickle(_)" [self, record]]) (on W "Exception" fun _ => do_ W "_.handleError(_)" [self, record])
/-- Lib/logging/handlers.py:705-714 for `sock`, 977-986 for `socket`: the socket is taken out of the handler before it is closed. -/
def closeSock (n : String) : O → M U O Unit := fun self => do
  withX W (← W.attr "lock" self) fun _ => do
    let x ← W.attr n self
    if (← W.truth x) = true then
      W.setattr n self W.none
      do_ W "_.close()" [x]
    do_ W "logging.Handler.close(_)" [self]
/-- Lib/logging/handlers.py:727-732 -/
def dgramInit : O × O × O → M U O Unit := fun (self, host, port) => do
  do_ W "SocketHandler.__init__(_, _, _)" [self, host, port]
  W.setattr "closeOnError" self (W.bool false)
/-- Lib/logging/handlers.py:734-744 -/
def dgramSocket : O → M U O O := fun self => do
  let f := if W.isNone (← W.attr "port" self) = true then W.glob "socket.AF_UNIX" else W.glob "socket.AF_INET"
  W.call "socket.socket(_, _)" [f, W.glob "socket.SOCK_DGRAM"]
/-- Lib/logging/handlers.py:746-756. The socket can still be None at the end, for `createSocket` that waits; then the call is an AttributeError. -/
def dgramSend : O × O → M U O Unit := fun (self, data) => do
  if W.isNone (← W.attr "sock" self) = true then do_ W "_.createSocket()" [self]
  let x ← W.attr "sock" self
  do_ W "_.sendto(_, _)" [x, data, ← W.attr "address" self]

/-! ### SysLogHandler -/

structure SysArgs (O : Type) where
  address : Option O
  facility : Option O
  socktype : Option O
  timeout : Option O
/-- Lib/logging/handlers.py:866-890 -/
def sysInit : O × SysArgs O → M U O Unit := fun (self, a) => do
  do_ W "logging.Handler.__init__(_)" [self]
  W.setattr "address" self (a.address.getD (W.tup [W.s "localhost", W.int 514]))
  W.setattr "facility" self (a.facility.getD (W.int 1))
  W.setattr "socktype" self (a.socktype.getD W.none)
  W.setattr "timeout" self (a.timeout.getD W.none)
  W.setattr "socket" self W.none
  tryX (do_ W "_.createSocket()" [self]) (on W "socket.gaierror" fun _ => return ())
/-- `self.socket = socket.socket(socket.AF_UNIX, t)`, then `self.socket.connect(address); self.socktype = t` with `bad` for an OSError of these two: Lib/logging/handlers.py:896-902, 907-914 -/
def tryType (self address t : O) (bad : O → M U O Unit) : M U O Unit := do
  W.setattr "socket" self (← W.call "socket.socket(_, _)" [W.glob "socket.AF_UNIX", t])
  tryX (do do_ W "_.connect(_)" [← W.attr "socket" self, address]; W.setattr "socktype" self t) (on W "OSError" fun e => do
    do_ W "_.close()" [← W.attr "socket" self]
    bad e)
/-- Lib/logging/handlers.py:892-914 -/
def connectUnix : O × O → M U O Unit := fun (self, address) => do
  let t ← W.attr "socktype" self
  tryType W self address (if W.isNone t = true then W.glob "socket.SOCK_DGRAM" else t) fun e => do
    if W.isNone (← W.attr "socktype" self) = false then raise e else tryType W self address (W.glob "socket.SOCK_STREAM") raise
/-- Lib/logging/handlers.py:947-958: one address. `.inr`: the loop ends with this socket. `.inl`: the exception, for the next address. -/
def tryAddress (self af t proto sa : O) : M U O (O ⊕ O) := do
  let r : O ⊕ O ← tryX (do let x ← W.call "socket.socket(_, _, _)" [af, t, proto]; return Sum.inr x) (on W "OSError" fun e => return Sum.inl e)
  match r with
  | .inl e => return .inl e
  | .inr x =>
    tryX (do
        if (← W.truth (← W.attr "timeout" self)) = true then do_ W "_.settimeout(_)" [x, ← W.attr "timeout" self]
        if (← W.test "_ == _" [t, W.glob "socket.SOCK_STREAM"]) = true then do_ W "_.connect(_)" [x, sa]
        return Sum.inr x)
      (on W "OSError" fun e => do do_ W "_.close()" [x]; return Sum.inl e)
/-- Lib/logging/handlers.py:945-958: the exception of the last address or the socket, none if there was no address; and the type of the last address that was looked at. `af, socktype, proto, _, sa = res` with another number of items is ValueError. -/
def addresses (n : Nat) (self ress t : O) : M U O (Option (O ⊕ O) × O) := do
  let it ← W.call "iter(_)" [ress]
  whileX W (fun (x : Option (O ⊕ O) × O) => do
    match ← W.next it with
    | none => return .inr x
    | some res => match ← W.items res with
      | [af, t, proto, _, sa] => match ← tryAddress W self af t proto sa with
        | .inl e => return .inl (some (.inl e), t)
        | .inr y => return .inr (some (.inr y), t)
      | l => fail W "ValueError" (if l.length < 5 then cs "not enough values to unpack (expected 5, got " ++ digits l.length ++ cs ")" else cs "too many values to unpack (expected 5, got " ++ digits l.length ++ cs ")")) n (none, t)
where digits (n : Nat) : T := (Nat.repr n).toList.map Char.toNat
/-- Lib/logging/handlers.py:916-962 -/
def sysCreate (n : Nat) : O → M U O Unit := fun self => do
  let address ← W.attr "address" self
  let t ← W.attr "socktype" self
  if (← W.test "isinstance(_, str)" [address]) = true then
    W.setattr "unixsocket" self (W.bool true)
    tryX (do_ W "_._connect_unixsocket(_)" [self, address]) (on W "OSError" fun _ => return ())
  else
    W.setattr "unixsocket" self (W.bool false)
    let t := if W.isNone t = true then W.glob "socket.SOCK_DGRAM" else t
    let (host, port) ← W.pair address
    let ress ← W.call "socket.getaddrinfo(_, _, _, _)" [host, port, W.int 0, t]
    if (← W.truth ress) = false then fail W "OSError" (cs "getaddrinfo returns an empty list") else
    let (r, t) ← addresses W n self ress t
    match r with
    | none => fail W "UnboundLocalError" (cs "cannot access local variable 'err' where it is not associated with a value")
    | some (.inl e) => raise e
    | some (.inr x) =>
      W.setattr "socket" self x
      W.setattr "socktype" self t
/-- Lib/logging/handlers.py:964-975 -/
def encodePriority : O × O × O → M U O O := fun (self, f, p) => do
  let f ← if (← W.test "isinstance(_, str)" [f]) = true then do W.call "_[_]" [← W.attr "facility_names" self, f] else pure f
  let p ← if (← W.test "isinstance(_, str)" [p]) = true then do W.call "_[_]" [← W.attr "priority_names" self, p] else pure p
  W.call "_ | _" [← W.call "_ << _" [f, W.int 3], p]
/-- Lib/logging/handlers.py:988-996 -/
def mapPriority : O × O → M U O O := fun (self, name) => do W.call "_.get(_, _)" [← W.attr "priority_map" self, name, W.s "warning"]
/-- Lib/logging/handlers.py:1009-1022: the bytes of the record -/
def sysBytes (self record : O) : M U O O := do
  let m ← W.call "_.format(_)" [self, record]
  let m ← if (← W.truth (← W.attr "ident" self)) = true then do W.call "_ + _" [← W.attr "ident" self, m] else pure m
  let m ← if (← W.truth (← W.attr "append_nul" self)) = true then W.call "_ += _" [m, W.str [0]] else pure m
  let f ← W.attr "facility" self
  let p ← W.call "_.mapPriority(_)" [self, ← W.attr "levelname" record]
  let p ← fmt W "<%d>" (← W.call "_.encodePriority(_, _)" [self, f, p])
  let p ← W.call "_.encode(_)" [p, W.s "utf-8"]
  let m ← W.call "_.encode(_)" [m, W.s "utf-8"]
  W.call "_ + _" [p, m]
/-- Lib/logging/handlers.py:1024-1037 -/
def sysSend (self m : O) : M U O Unit := do
  if (← W.truth (← W.attr "socket" self)) = false then do_ W "_.createSocket()" [self]
  if (← W.truth (← W.attr "unixsocket" self)) = true then
    tryX (do do_ W "_.send(_)" [← W.attr "socket" self, m]) (on W "OSError" fun _ => do
      do_ W "_.close()" [← W.attr "socket" self]
      do_ W "_._connect_unixsocket(_)" [self, ← W.attr "address" self]
      do_ W "_.send(_)" [← W.attr "socket" self, m])
  else if (← W.test "_ == _" [← W.attr "socktype" self, W.glob "socket.SOCK_DGRAM"]) = true then
    let x ← W.attr "socket" self
    do_ W "_.sendto(_, _)" [x, m, ← W.attr "address" self]
  else do_ W "_.sendall(_)" [← W.attr "socket" self, m]
/-- Lib/logging/handlers.py:1001-1039 -/
def sysEmit : O × O → M U O Unit := fun (self, record) =>
  tryX (do sysSend W self (← sysBytes W self record)) (on W "Exception" fun _ => do_ W "_.handleError(_)" [self, record])

/-! ### SMTPHandler -/

structure MailArgs (O : Type) where
  mailhost : O
  fromaddr : O
  toaddrs : O
  subject : O
  credentials : Option O
  secure : Option O
  timeout : Option O
/-- Lib/logging/handlers.py:1045-1079 -/
def mailInit : O × MailArgs O → M U O Unit := fun (self, a) => do
  do_ W "logging.Handler.__init__(_)" [self]
  let (host, port) ← if (← W.test "isinstance(_, (list, tuple))" [a.mailhost]) = true then W.pair a.mailhost else pure (a.mailhost, W.none)
  W.setattr "mailhost" self host
  W.setattr "mailport" self port
  let c := a.credentials.getD W.none
  if (← W.test "isinstance(_, (list, tuple))" [c]) = true then
    let (u, p) ← W.pair c
    W.setattr "username" self u
    W.setattr "password" self p
  else W.setattr "username" self W.none
  W.setattr "fromaddr" self a.fromaddr
  let to := if (← W.test "isinstance(_, str)" [a.toaddrs]) = true then W.lst [a.toaddrs] else a.toaddrs
  W.setattr "toaddrs" self to
  W.setattr "subject" self a.subject
  W.setattr "secure" self (a.secure.getD W.none)
  W.setattr "timeout" self (a.timeout.getD (W.glob "5.0"))
/-- `return self.n`, where the record is not looked at: Lib/logging/handlers.py:1081-1088 -/
def attrOf (n : String) : O × O → M U O O := fun (self, _) => W.attr n self
/-- Lib/logging/handlers.py:1115-1123: `self.secure[i]`, None after an IndexError -/
def secureAt (self : O) (i : Int) : M U O O := tryX (do W.call "_[_]" [← W.attr "secure" self, W.int i]) (on W "IndexError" fun _ => return W.none)
/-- Lib/logging/handlers.py:1111-1131 -/
def mailLogin (self smtp : O) : M U O Unit := do
  if (← W.truth (← W.attr "username" self)) = true then
    if W.isNone (← W.attr "secure" self) = false then
      do_ W "import ssl" []
      let key ← secureAt W self 0
      let cert ← secureAt W self 1
      let c ← W.call "ssl._create_stdlib_context(certfile=_, keyfile=_)" [cert, key]
      do_ W "_.ehlo()" [smtp]
      do_ W "_.starttls(context=_)" [smtp, c]
      do_ W "_.ehlo()" [smtp]
    let u ← W.attr "username" self
    do_ W "_.login(_, _)" [smtp, u, ← W.attr "password" self]
/-- Lib/logging/handlers.py:1097-1133 -/
def mailSend (self record : O) : M U O Unit := do
  do_ W "import smtplib" []
  do_ W "from email.message import EmailMessage" []
  do_ W "import email.utils" []
  let port ← W.attr "mailport" self
  let port := if (← W.truth port) = false then W.glob "smtplib.SMTP_PORT" else port
  let host ← W.attr "mailhost" self
  let smtp ← W.call "smtplib.SMTP(_, _, timeout=_)" [host, port, ← W.attr "timeout" self]
  let msg ← W.call "EmailMessage()" []
  do_ W "_[_] = _" [msg, W.s "From", ← W.attr "fromaddr" self]
  do_ W "_[_] = _" [msg, W.s "To", ← join W "," (← W.attr "toaddrs" self)]
  do_ W "_[_] = _" [msg, W.s "Subject", ← W.call "_.getSubject(_)" [self, record]]
  do_ W "_[_] = _" [msg, W.s "Date", ← W.call "email.utils.localtime()" []]
  do_ W "_.set_content(_)" [msg, ← W.call "_.format(_)" [self, record]]
  mailLogin W self smtp
  do_ W "_.send_message(_)" [smtp, msg]
  do_ W "_.quit()" [smtp]
/-- Lib/logging/handlers.py:1090-1135 -/
def mailEmit : O × O → M U O Unit := fun (self, record) => tryX (mailSend W self record) (on W "Exception" fun _ => do_ W "_.handleError(_)" [self, record])

/-! ### NTEventLogHandler -/

/-- What `m` gives goes to `f`; after an ImportError of `m` the variable keeps the value `d`, and that is all. -/
def orKeep (d : O) (m : M U O O) (f : O → M U O O) : M U O O := do
  match ← tryX (do let x ← m; return some x) (on W "ImportError" fun _ => return none) with
  | some x => f x
  | none => return d
/-- Lib/logging/handlers.py:1154-1160: `dllname` after the block. It is set three times, and an ImportError leaves the last value. -/
def serviceDll (d : O) : M U O O :=
  orKeep W d (do
    do_ W "import win32evtlogutil" []
    W.call "os.path.split(_)" [← W.attr "__file__" (W.glob "win32evtlogutil")]) fun p =>
  orKeep W p (do W.call "os.path.split(_)" [← W.call "_[_]" [p, W.int 0]]) fun q =>
  orKeep W q (do W.call "os.path.join(_, _)" [← W.call "_[_]" [q, W.int 0], W.s "win32service.pyd"]) pure
/-- Lib/logging/handlers.py:1147-1177 -/
def ntInit : O × O × Option O × Option O → M U O Unit := fun (self, app, dll, logtype) => do
  do_ W "logging.Handler.__init__(_)" [self]
  do_ W "import _winapi" []
  W.setattr "_winapi" self (W.glob "_winapi")
  W.setattr "appname" self app
  let dll := dll.getD W.none
  let logtype := logtype.getD (W.s "Application")
  let dll ← if (← W.truth dll) = false then serviceDll W dll else pure dll
  W.setattr "dllname" self dll
  W.setattr "logtype" self logtype
  tryX (do_ W "_._add_source_to_registry(_, _, _)" [self, app, dll, logtype]) (on W "PermissionError" fun _ => return ())
  W.setattr "deftype" self (W.glob "_winapi.EVENTLOG_ERROR_TYPE")
  let info := W.glob "_winapi.EVENTLOG_INFORMATION_TYPE"
  let err := W.glob "_winapi.EVENTLOG_ERROR_TYPE"
  W.setattr "typemap" self (W.clo "{10: _, 20: _, 30: _, 40: _, 50: _}" [info, info, W.glob "_winapi.EVENTLOG_WARNING_TYPE", err, err])
/-- Lib/logging/handlers.py:1180-1188 -/
def addSource : O × O × O → M U O Unit := fun (app, dll, logtype) => do
  do_ W "import winreg" []
  let l ← W.text logtype
  let a ← W.text app
  withX W (← W.call "winreg.CreateKey(_, _)" [W.glob "winreg.HKEY_LOCAL_MACHINE", W.str (cs "SYSTEM\\CurrentControlSet\\Services\\EventLog\\" ++ l ++ cs "\\" ++ a)]) fun key => do
    if (← W.truth dll) = true then do_ W "winreg.SetValueEx(_, _, _, _, _)" [key, W.s "EventMessageFile", W.int 0, W.glob "winreg.REG_EXPAND_SZ", dll]
    do_ W "winreg.SetValueEx(_, _, _, _, _)" [key, W.s "TypesSupported", W.int 0, W.glob "winreg.REG_DWORD", W.int 7]
/-- `return i`: Lib/logging/handlers.py:1190-1198 for 1, 1200-1207 for 0 -/
def constInt (i : Int) : O × O → M U O O := fun _ => return W.int i
/-- Lib/logging/handlers.py:1209-1220 -/
def eventType : O × O → M U O O := fun (self, record) => do
  let m ← W.attr "typemap" self
  let l ← W.attr "levelno" record
  W.call "_.get(_, _)" [m, l, ← W.attr "deftype" self]
/-- Lib/logging/handlers.py:1222-1242 -/
def ntEmit : O × O → M U O Unit := fun (self, record) =>
  tryX (do
      let id ← W.call "_.getMessageID(_)" [self, record]
      let cat ← W.call "_.getEventCategory(_)" [self, record]
      let type ← W.call "_.getEventType(_)" [self, record]
      let msg ← W.call "_.format(_)" [self, record]
      let w ← W.attr "_winapi" self
      let handle ← W.call "_.RegisterEventSource(_, _)" [w, W.none, ← W.attr "appname" self]
      finallyX (do do_ W "_.ReportEvent(_, _, _, _, _)" [← W.attr "_winapi" self, handle, type, cat, id, msg]) (do do_ W "_.DeregisterEventSource(_)" [← W.attr "_winapi" self, handle]))
    (on W "Exception" fun _ => do_ W "_.handleError(_)" [self, record])
/-- Lib/logging/handlers.py:1244-1255 -/
def ntClose : O → M U O Unit := fun self => do_ W "logging.Handler.close(_)" [self]

/-! ### HTTPHandler -/

structure HttpArgs (O : Type) where
  host : O
  url : O
  method : Option O
  secure : Option O
  credentials : Option O
  context : Option O
/-- Lib/logging/handlers.py:1262-1280 -/
def httpInit : O × HttpArgs O → M U O Unit := fun (self, a) => do
  do_ W "logging.Handler.__init__(_)" [self]
  let method ← W.call "_.upper()" [a.method.getD (W.s "GET")]
  let secure := a.secure.getD (W.bool false)
  let context := a.context.getD W.none
  if (← Op.oneOf W method ["GET", "POST"]) = false then fail W "ValueError" (cs "method must be GET or POST")
  else if (← W.truth secure) = false ∧ W.isNone context = false then fail W "ValueError" (cs "context parameter only makes sense with secure=True")
  else
    W.setattr "host" self a.host
    W.setattr "url" self a.url
    W.setattr "method" self method
    W.setattr "secure" self secure
    W.setattr "credentials" self (a.credentials.getD W.none)
    W.setattr "context" self context
/-- Lib/logging/handlers.py:1282-1288 -/
def mapRecord : O × O → M U O O := fun (_, record) => W.attr "__dict__" record
/-- Lib/logging/handlers.py:1290-1302 -/
def getConnection : O × O × O → M U O O := fun (self, host, secure) => do
  do_ W "import http.client" []
  if (← W.truth secure) = true then W.call "http.client.HTTPSConnection(_, context=_)" [host, ← W.attr "context" self]
  else W.call "http.client.HTTPConnection(_)" [host]
/-- `self.method == t` -/
def methodIs (self : O) (t : String) : M U O Bool := do W.test "_ == _" [← W.attr "method" self, W.s t]
/-- Lib/logging/handlers.py:1331-1339 -/
def httpHeaders (self h data : O) : M U O Unit := do
  if (← methodIs W self "POST") = true then
    do_ W "_.putheader(_, _)" [h, W.s "Content-type", W.s "application/x-www-form-urlencoded"]
    do_ W "_.putheader(_, _)" [h, W.s "Content-length", ← W.call "str(_)" [W.int (← W.num "len(_)" [data])]]
  if (← W.truth (← W.attr "credentials" self)) = true then
    do_ W "import base64" []
    let t ← fmt W "%s:%s" (← W.attr "credentials" self)
    let t ← W.call "base64.b64encode(_)" [← W.call "_.encode(_)" [t, W.s "utf-8"]]
    let t ← W.call "_.decode(_)" [← W.call "_.strip()" [t], W.s "ascii"]
    do_ W "_.putheader(_, _)" [h, W.s "Authorization", ← W.call "_ + _" [W.s "Basic ", t]]
/-- Lib/logging/handlers.py:1316-1321 -/
def httpUrl (self url data : O) : M U O O := do
  if (← methodIs W self "GET") = true then
    let sep := if 0 ≤ (← W.num "_.find(_)" [url, W.s "?"]) then W.s "&" else W.s "?"
    W.call "_ + _" [url, ← W.call "_ % _" [W.s "%c%s", W.tup [sep, data]]]
  else return url
/-- Lib/logging/handlers.py:1311-1343. The host without its port, `host[:i]` (:1327), is made and not used. -/
def httpSend (self record : O) : M U O Unit := do
  do_ W "import urllib.parse" []
  let host ← W.attr "host" self
  let h ← W.call "_.getConnection(_, _)" [self, host, ← W.attr "secure" self]
  let url ← W.attr "url" self
  let data ← W.call "urllib.parse.urlencode(_)" [← W.call "_.mapLogRecord(_)" [self, record]]
  let url ← httpUrl W self url data
  do_ W "_.putrequest(_, _)" [h, ← W.attr "method" self, url]
  let i ← W.num "_.find(_)" [host, W.s ":"]
  if 0 ≤ i then do_ W "_[:_]" [host, W.int i]
  httpHeaders W self h data
  do_ W "_.endheaders()" [h]
  if (← methodIs W self "POST") = true then do_ W "_.send(_)" [h, ← W.call "_.encode(_)" [data, W.s "utf-8"]]
  do_ W "_.getresponse()" [h]
/-- Lib/logging/handlers.py:1304-1345 -/
def httpEmit : O × O → M U O Unit := fun (self, record) => tryX (httpSend W self record) (on W "Exception" fun _ => do_ W "_.handleError(_)" [self, record])
end
end PyLean.TextLibs.Lh
