import PyLean.TextLibs.Lf.File

/-! Lib/logging/config.py:501-1093, CPython 3.15.2: DictConfigurator, dictConfig, and the server that takes a configuration from a socket -/

namespace PyLean.TextLibs.Lf

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (now onAll failF)
open PyLean.TextLibs.Op (fmt over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- Lib/logging/config.py:501-526 -/
def queueLike : O → M U O O := fun x => do
  if (← W.test "isinstance(_, (queue.Queue, queue.SimpleQueue))" [x]) = true then return W.bool true else
  do_ W "from multiprocessing.queues import Queue" []
  if (← W.test "isinstance(_, Queue)" [x]) = true then return W.bool true else
  if (← W.test "callable(_)" [← W.call "getattr(_, 'put_nowait', None)" [x]]) = false then return W.bool false else
  return W.bool (← W.test "callable(_)" [← W.call "getattr(_, 'get', None)" [x]])

/-! ### configure -/

/-- `except Exception as e: raise ValueError(t % x) from e` -/
def orBad {α : Type} (m : M U O α) (t : String) (x : O) : M U O α := tryX m (on W "Exception" fun e => failFrom W "ValueError" t x e)
/-- `config.get(name, d)` -/
def part (config : O) (n : String) (d : O) : M U O O := W.call "_.get(_, _)" [config, W.s n, d]
/-- Lib/logging/config.py:552-560 -/
def newLevel (handlers name : O) : M U O Unit := orBad W (do
    let h ← W.call "_[_]" [← now W "logging._handlers", name]
    let l ← part W (← idx W handlers name) "level" W.none
    if (← W.truth l) = true then do_ W "_.setLevel(_)" [h, ← W.call "logging._checkLevel(_)" [l]]) "Unable to configure handler %r" name
/-- Lib/logging/config.py:568-574 and 681-687; `f` is the call of `configure_root`. -/
def rootPart (config : O) (f : O → M U O Unit) : M U O Unit := do
  let root ← part W config "root" W.none
  if (← W.truth root) = true then tryX (f root) (on W "Exception" fun e => raiseFrom W "ValueError" (W.s "Unable to configure root logger") e)
/-- Lib/logging/config.py:546-574 -/
def incremental (n : Nat) (self config empty : O) : M U O Unit := do
  let handlers ← part W config "handlers" empty
  over W n handlers () fun _ name => do
    if (← isIn W name (← now W "logging._handlers")) = false then failF W "ValueError" "No handler found with name %r" name else newLevel W handlers name
  let loggers ← part W config "loggers" empty
  over W n loggers () fun _ name => orBad W (do do_ W "_.configure_logger(_, _, _)" [self, name, ← idx W loggers name, W.bool true]) "Unable to configure logger %r" name
  rootPart W config fun root => do_ W "_.configure_root(_, _)" [self, root, W.bool true]
/-- Lib/logging/config.py:581-588 and 590-596: each item is replaced by what the method makes of it. -/
def makeEach (n : Nat) (self config empty : O) (p f t : String) : M U O Unit := do
  let l ← part W config p empty
  over W n l () fun _ name => orBad W (do do_ W "_[_] = _" [l, name, ← W.call f [self, ← idx W l name]]) t name
/-- Lib/logging/config.py:605-607 and 618-620 -/
def makeHandler (self handlers name : O) : M U O Unit := do
  let h ← W.call "_.configure_handler(_)" [self, ← idx W handlers name]
  W.setattr "name" h name
  do_ W "_[_] = _" [handlers, name, h]
/-- Lib/logging/config.py:601-623 -/
def makeHandlers (n : Nat) (self config empty : O) : M U O Unit := do
  let handlers ← part W config "handlers" empty
  let deferred ← W.call "[]" []
  over W n (← W.call "sorted(_)" [handlers]) () fun _ name =>
    tryX (makeHandler W self handlers name) (on W "Exception" fun e => do
      if (← W.test "_ in _" [W.s " not configured yet", W.str (← W.text (← W.attr "__cause__" e))]) = true then do_ W "_.append(_)" [deferred, name]
      else failFrom W "ValueError" "Unable to configure handler %r" name e)
  over W n deferred () fun _ name => orBad W (makeHandler W self handlers name) "Unable to configure handler %r" name
/-- Lib/logging/config.py:576-687 -/
def full (n : Nat) (self config empty : O) : M U O Unit := do
  let disable ← W.call "_.pop(_, _)" [config, W.s "disable_existing_loggers", W.bool true]
  do_ W "_clearExistingHandlers()" []
  makeEach W n self config empty "formatters" "_.configure_formatter(_)" "Unable to configure formatter %r"
  makeEach W n self config empty "filters" "_.configure_filter(_)" "Unable to configure filter %r"
  makeHandlers W n self config empty
  let root ← now W "logging.root"
  let existing ← loggerNames W root
  let children ← W.call "[]" []
  let loggers ← part W config "loggers" empty
  over W n loggers () fun _ name => do
    takeOut W n existing children name
    orBad W (do do_ W "_.configure_logger(_, _)" [self, name, ← idx W loggers name]) "Unable to configure logger %r" name
  do_ W "_handle_existing_loggers(_, _, _)" [existing, children, disable]
  rootPart W config fun root => do_ W "_.configure_root(_)" [self, root]
/-- Lib/logging/config.py:534-687 -/
def configure (n : Nat) : O → M U O Unit := fun self => do
  let config ← W.attr "config" self
  if (← isIn W (W.s "version") config) = false then fail W "ValueError" (cs "dictionary doesn't specify a version") else
  if (← W.test "_ != _" [← idx W config (W.s "version"), W.int 1]) = true then failF W "ValueError" "Unsupported version: %s" (← idx W config (W.s "version")) else
  let inc ← W.call "_.pop(_, _)" [config, W.s "incremental", W.bool false]
  let empty ← W.call "{}" []
  withX W (← now W "logging._lock") fun _ => do
    if (← W.truth inc) = true then incremental W n self config empty else full W n self config empty

/-! ### The parts of a configuration -/

/-- Lib/logging/config.py:705-729 -/
def plainFormatter (config : O) : M U O O := do
  let f ← part W config "format" W.none
  let d ← part W config "datefmt" W.none
  let st ← part W config "style" (W.s "%")
  let cn ← part W config "class" W.none
  let defaults ← part W config "defaults" W.none
  let c ← if (← W.truth cn) = false then pure (W.glob "logging.Formatter") else W.call "_resolve(_)" [cn]
  let kw ← W.call "{}" []
  if W.isNone defaults = false then do_ W "_[_] = _" [kw, W.s "defaults", defaults]
  if (← isIn W (W.s "validate") config) = true then W.call "_(_, _, _, _, **_)" [c, f, d, st, ← idx W config (W.s "validate"), kw]
  else W.call "_(_, _, _, **_)" [c, f, d, st, kw]
/-- Lib/logging/config.py:689-731 -/
def confFormatter : O × O → M U O O := fun (self, config) => do
  if (← isIn W (W.s "()") config) = true then
    let factory ← idx W config (W.s "()")
    tryX (W.call "_.configure_custom(_)" [self, config]) (on W "TypeError" fun e => do
      if (← W.test "_ in _" [W.s "'format'", W.str (← W.text e)]) = false then raise e else
      do_ W "_[_] = _" [config, W.s "fmt", ← W.call "_.pop(_)" [config, W.s "format"]]
      do_ W "_[_] = _" [config, W.s "()", factory]
      W.call "_.configure_custom(_)" [self, config])
  else plainFormatter W config
/-- Lib/logging/config.py:733-740 -/
def confFilter : O × O → M U O O := fun (self, config) => do
  if (← isIn W (W.s "()") config) = true then W.call "_.configure_custom(_)" [self, config]
  else W.call "logging.Filter(_)" [← part W config "name" (W.s "")]
/-- `self.config[n][x]` -/
def named (self : O) (n : String) (x : O) : M U O O := do idx W (← idx W (← W.attr "config" self) (W.s n)) x
/-- Lib/logging/config.py:742-752 -/
def addFilters (n : Nat) : O × O × O → M U O Unit := fun (self, x, filters) => do
  over W n filters () fun _ f => orBad W (do
    let own ← if (← W.test "callable(_)" [f]) = true then pure true else W.test "callable(_)" [← W.call "getattr(_, 'filter', None)" [f]]
    do_ W "_.addFilter(_)" [x, ← if own = true then pure f else named W self "filters" f]) "Unable to add filter %r" f
/-- Lib/logging/config.py:754-767 -/
def queueHandler : O × O × O → M U O O := fun (_, klass, kw) => do
  let q ← if (← isIn W (W.s "queue") kw) = true then W.call "_.pop(_)" [kw, W.s "queue"] else W.call "queue.Queue()" []
  let rhl ← W.call "_.pop(_, _)" [kw, W.s "respect_handler_level", W.bool false]
  let lk ← W.call "_.pop(_, _)" [kw, W.s "listener", W.glob "logging.handlers.QueueListener"]
  let hs ← W.call "_.pop(_, _)" [kw, W.s "handlers", ← W.call "[]" []]
  let listener ← W.call "_(_, *_, respect_handler_level=_)" [lk, q, hs, rhl]
  let h ← W.call "_(_, **_)" [klass, q, kw]
  W.setattr "listener" h listener
  return h
/-- `raise TypeError(t % x)` -/
def badType {α : Type} (t : String) (x : O) : M U O α := failF W "TypeError" t x
/-- What Python raises for a name that has no value yet -/
def unbound {α : Type} (n : String) : M U O α := fail W "UnboundLocalError" (cs ("cannot access local variable '" ++ n ++ "' where it is not associated with a value"))
/-- Lib/logging/config.py:793-805. An exception of `config['target']` itself comes before `tn` has a value. -/
def memoryPart (self config copy : O) : M U O Unit := do
  if (← isIn W (W.s "flushLevel") config) = true then
    do_ W "_[_] = _" [config, W.s "flushLevel", ← W.call "logging._checkLevel(_)" [← idx W config (W.s "flushLevel")]]
  if (← isIn W (W.s "target") config) = true then
    let tn ← tryX (idx W config (W.s "target")) (on W "Exception" fun _ => unbound W "tn")
    orBad W (do
      let th ← named W self "handlers" tn
      if (← W.test "isinstance(_, logging.Handler)" [th]) = false then
        do_ W "_.update(_)" [config, copy]
        fail W "TypeError" (cs "target not configured yet")
      else do_ W "_[_] = _" [config, W.s "target", th]) "Unable to set target handler %r" tn
/-- Lib/logging/config.py:810-823 -/
def queuePart (self config : O) : M U O Unit := do
  if (← isIn W (W.s "queue") config) = true then
    let q ← idx W config (W.s "queue")
    let bad : M U O Unit := badType W "Invalid queue specifier %r" q
    if (← W.test "isinstance(_, str)" [q]) = true then
      let f ← W.call "_.resolve(_)" [self, q]
      if (← W.test "callable(_)" [f]) = false then bad else do_ W "_[_] = _" [config, W.s "queue", ← W.call "_()" [f]]
    else if (← W.test "isinstance(_, dict)" [q]) = true then
      if (← isIn W (W.s "()") q) = false then bad else do_ W "_[_] = _" [config, W.s "queue", ← W.call "_.configure_custom(_)" [self, ← W.call "dict(_)" [q]]]
    else if (← asks W "_is_queue_like_object(_)" [q]) = false then bad
/-- `raise TypeError('Invalid listener specifier %r' % l)` -/
def badListener {α : Type} (l : O) : M U O α := badType W "Invalid listener specifier %r" l
/-- Lib/logging/config.py:831-841: what the text or the dict stands for -/
def listenerOf (self l : O) : M U O O := do
  if (← W.test "isinstance(_, str)" [l]) = true then
    let x ← W.call "_.resolve(_)" [self, l]
    if (← W.test "isinstance(_, type)" [x]) = true then
      if (← W.test "issubclass(_, logging.handlers.QueueListener)" [x]) = false then badListener W l else return x
    else return x
  else if (← W.test "isinstance(_, dict)" [l]) = true then
    if (← isIn W (W.s "()") l) = false then badListener W l else W.call "_.configure_custom(_)" [self, ← W.call "dict(_)" [l]]
  else badListener W l
/-- Lib/logging/config.py:825-844 -/
def listenerPart (self config : O) : M U O Unit := do
  if (← isIn W (W.s "listener") config) = true then
    let l ← idx W config (W.s "listener")
    if (← W.test "isinstance(_, type)" [l]) = true then
      if (← W.test "issubclass(_, logging.handlers.QueueListener)" [l]) = false then badListener W l
    else
      let x ← listenerOf W self l
      if (← W.test "callable(_)" [x]) = false then badListener W l else do_ W "_[_] = _" [config, W.s "listener", x]
/-- `except Exception as e: raise ValueError('Unable to set required handler %r' % hn) from e`, for the last value of `hn`, if it has one -/
def orBadHandler {α : Type} (hn : Option O) (m : M U O α) : M U O α := tryX m (on W "Exception" fun e => match hn with
  | none => unbound W "hn"
  | some hn => failFrom W "ValueError" "Unable to set required handler %r" hn e)
/-- Lib/logging/config.py:845-857 -/
def handlersPart (n : Nat) (self config copy : O) : M U O Unit := do
  if (← isIn W (W.s "handlers") config) = true then
    let hlist ← W.call "[]" []
    let it ← orBadHandler W none (do W.call "iter(_)" [← idx W config (W.s "handlers")])
    whileX W (fun hn => do
      match ← orBadHandler W hn (W.next it) with
      | none => return .inr ()
      | some hn => do
        orBadHandler W (some hn) (do
          let h ← named W self "handlers" hn
          if (← W.test "isinstance(_, logging.Handler)" [h]) = false then
            do_ W "_.update(_)" [config, copy]
            badType W "Required handler %r is not configured yet" hn
          else do_ W "_.append(_)" [hlist, h])
        return .inl (some hn)) n none
    do_ W "_[_] = _" [config, W.s "handlers", hlist]
/-- Lib/logging/config.py:858-863: whether the class is this one and the option is there; then it is made a tuple. -/
def tuplePart (self config : O) (o : String) : M U O Unit := do do_ W "_[_] = _" [config, W.s o, ← W.call "_.as_tuple(_)" [self, ← idx W config (W.s o)]]
/-- Lib/logging/config.py:787-867 -/
def classPart (n : Nat) (self config copy : O) : M U O O := do
  let cn ← W.call "_.pop(_)" [config, W.s "class"]
  let klass ← if (← W.test "callable(_)" [cn]) = true then pure cn else W.call "_.resolve(_)" [self, cn]
  let isA (c : String) (o : String) : M U O Bool := do if (← W.test c [klass]) = true then isIn W (W.s o) config else return false
  if (← W.test "issubclass(_, logging.handlers.MemoryHandler)" [klass]) = true then memoryPart W self config copy
  else if (← W.test "issubclass(_, logging.handlers.QueueHandler)" [klass]) = true then
    queuePart W self config
    listenerPart W self config
    handlersPart W n self config copy
  else if (← isA "issubclass(_, logging.handlers.SMTPHandler)" "mailhost") = true then tuplePart W self config "mailhost"
  else if (← isA "issubclass(_, logging.handlers.SysLogHandler)" "address") = true then tuplePart W self config "address"
  if (← W.test "issubclass(_, logging.handlers.QueueHandler)" [klass]) = true then W.call "functools.partial(_, _)" [← W.attr "_configure_queue_handler" self, klass] else return klass
/-- Lib/logging/config.py:871-890 -/
def makeIt (factory kw : O) : M U O O :=
  tryX (W.call "_(**_)" [factory, kw]) (on W "TypeError" fun e => do
    if (← W.test "_ in _" [W.s "'stream'", W.str (← W.text e)]) = false then raise e else
    do_ W "_[_] = _" [kw, W.s "strm", ← W.call "_.pop(_)" [kw, W.s "stream"]]
    let r ← W.call "_(**_)" [factory, kw]
    do_ W "import warnings" []
    do_ W "warnings.warn(_, _, stacklevel=_)" [W.s "Support for custom logging handlers with the 'strm' argument is deprecated and scheduled for removal in Python 3.16. Define handlers with the 'stream' argument instead.", W.glob "DeprecationWarning", W.int 2]
    return r)
/-- Lib/logging/config.py:891-901: what is done with the new handler -/
def finish (n : Nat) (self config f level filters r : O) : M U O O := do
  if (← W.truth f) = true then do_ W "_.setFormatter(_)" [r, f]
  if W.isNone level = false then do_ W "_.setLevel(_)" [r, ← W.call "logging._checkLevel(_)" [level]]
  if (← W.truth filters) = true then do_ W "_.add_filters(_, _)" [self, r, filters]
  giveProps W n config r
  return r
/-- Lib/logging/config.py:781-867 -/
def factoryOf (n : Nat) (self config copy : O) : M U O O := do
  if (← isIn W (W.s "()") config) = true then
    let c ← W.call "_.pop(_)" [config, W.s "()"]
    if (← W.test "callable(_)" [c]) = false then W.call "_.resolve(_)" [self, c] else return c
  else classPart W n self config copy
/-- Lib/logging/config.py:769-901 -/
def confHandler (n : Nat) : O × O → M U O O := fun (self, config) => do
  let copy ← W.call "dict(_)" [config]
  let f ← W.call "_.pop(_, _)" [config, W.s "formatter", W.none]
  let f ← if (← W.truth f) = true then orBad W (named W self "formatters" f) "Unable to set formatter %r" f else pure f
  let level ← W.call "_.pop(_, _)" [config, W.s "level", W.none]
  let filters ← W.call "_.pop(_, _)" [config, W.s "filters", W.none]
  let factory ← factoryOf W n self config copy
  let kw ← identKeys W n config
  finish W n self config f level filters (← makeIt W factory kw)
/-- Lib/logging/config.py:903-909 -/
def addHandlers (n : Nat) : O × O × O → M U O Unit := fun (self, logger, handlers) => do
  over W n handlers () fun _ h => orBad W (do do_ W "_.addHandler(_)" [logger, ← named W self "handlers" h]) "Unable to add handler %r" h
/-- Lib/logging/config.py:911-927 -/
def commonConfig (n : Nat) : O × O × O × Option O → M U O Unit := fun (self, logger, config, inc) => do
  let level ← part W config "level" W.none
  if W.isNone level = false then do_ W "_.setLevel(_)" [logger, ← W.call "logging._checkLevel(_)" [level]]
  if (← W.truth (inc.getD (W.bool false))) = false then
    dropHandlers W n logger
    let handlers ← part W config "handlers" W.none
    if (← W.truth handlers) = true then do_ W "_.add_handlers(_, _)" [self, logger, handlers]
    let filters ← part W config "filters" W.none
    if (← W.truth filters) = true then do_ W "_.add_filters(_, _)" [self, logger, filters]
/-- Lib/logging/config.py:929-936 -/
def confLogger : O × O × O × Option O → M U O Unit := fun (self, name, config, inc) => do
  let logger ← W.call "logging.getLogger(_)" [name]
  do_ W "_.common_logger_config(_, _, _)" [self, logger, config, inc.getD (W.bool false)]
  W.setattr "disabled" logger (W.bool false)
  let p ← part W config "propagate" W.none
  if W.isNone p = false then W.setattr "propagate" logger p
/-- Lib/logging/config.py:938-941 -/
def confRoot : O × O × Option O → M U O Unit := fun (self, config, inc) => do
  let root ← W.call "logging.getLogger()" []
  do_ W "_.common_logger_config(_, _, _)" [self, root, config, inc.getD (W.bool false)]
/-- Lib/logging/config.py:945-947. `dictConfigClass` is a name of the module that a program can set. -/
def dictConfig : O → M U O Unit := fun config => do
  let c ← now W "dictConfigClass"
  do_ W "_.configure()" [← W.call "_(_)" [c, config]]

/-! ### listen -/

/-- Lib/logging/config.py:950-1083: the two classes are made, and then a thread that is not started. -/
def listen : Option O × Option O → M U O O := fun (port, verify) =>
  W.call "Server(_, _, _, _)" [W.glob "ConfigSocketReceiver", W.glob "ConfigStreamHandler", port.getD (W.int 9030), verify.getD W.none]
/-- Lib/logging/config.py:998-1010 -/
def useConfig (chunk : O) : M U O Unit :=
  tryX (do
      do_ W "import json" []
      let d ← W.call "json.loads(_)" [chunk]
      if (← W.test "isinstance(_, dict)" [d]) = false then raise (W.exc "AssertionError" []) else do_ W "dictConfig(_)" [d])
    (on W "Exception" fun _ => do
      let f ← W.call "io.StringIO(_)" [chunk]
      tryX (do_ W "fileConfig(_)" [f]) (on W "Exception" fun _ => do_ W "traceback.print_exc()" []))
/-- Lib/logging/config.py:992-993: the rest of the bytes is asked for until there are enough. -/
def recvAll (n : Nat) (conn size chunk : O) : M U O O :=
  whileX W (fun chunk => do
    let k ← W.num "len(_)" [chunk]
    if (← W.test "_ < _" [W.int k, size]) = false then return .inr chunk else
    let k ← W.num "len(_)" [chunk]
    return .inl (← W.call "_ + _" [chunk, ← W.call "_.recv(_)" [conn, ← W.call "_ - _" [size, W.int k]]])) n chunk
/-- `self.server.<n>` -/
def ofServer (self : O) (n : String) : M U O O := do W.attr n (← W.attr "server" self)
/-- Lib/logging/config.py:994-1012: what is done with the bytes -/
def takeChunk (self chunk : O) : M U O Unit := do
  let chunk ← if W.isNone (← ofServer W self "verify") = false then W.call "_(_)" [← ofServer W self "verify", chunk] else pure chunk
  if W.isNone chunk = false then useConfig W (← W.call "_.decode(_)" [chunk, W.s "utf-8"])
  if (← W.truth (← ofServer W self "ready")) = true then do_ W "_.set()" [← ofServer W self "ready"]
/-- Lib/logging/config.py:978-1015 -/
def serveOne (n : Nat) : O → M U O Unit := fun self =>
  tryX (do
      let conn ← W.attr "connection" self
      let chunk ← W.call "_.recv(_)" [conn, W.int 4]
      if (← W.num "len(_)" [chunk]) = 4 then
        let size ← idx W (← W.call "struct.unpack(_, _)" [W.s ">L", chunk]) (W.int 0)
        takeChunk W self (← recvAll W n conn size (← W.call "_.recv(_)" [← W.attr "connection" self, size])))
    (on W "OSError" fun e => do if (← W.test "_ != _" [← W.attr "errno" e, W.glob "RESET_ERROR"]) = true then raise e)
structure RecvArgs (O : Type) where
  host : Option O
  port : Option O
  handler : Option O
  ready : Option O
  verify : Option O
/-- `any(info[0] == socket.AF_INET for info in infos)` -/
def anyInet (n : Nat) (infos : O) : M U O Bool := do
  let it ← W.call "iter(_)" [infos]
  whileX W (fun (_ : Unit) => do
    match ← W.next it with
    | none => return .inr false
    | some x => do if (← W.test "_ == _" [← idx W x (W.int 0), W.glob "socket.AF_INET"]) = true then return .inr true else return .inl ()) n ()
/-- Lib/logging/config.py:1025-1041 -/
def recvInit (n : Nat) : O × RecvArgs O → M U O Unit := fun (self, a) => do
  let host := a.host.getD (W.s "localhost")
  let port := a.port.getD (W.int 9030)
  let infos ← tryX (do return some (← W.call "socket.getaddrinfo(_, _, type=_)" [host, port, W.glob "socket.SOCK_STREAM"])) (on W "OSError" fun _ => return none)
  match infos with
  | none => pure ()
  | some infos => do if (← anyInet W n infos) = false then W.setattr "address_family" self (← idx W (← idx W infos (W.int 0)) (W.int 0))
  do_ W "ThreadingTCPServer.__init__(_, _, _)" [self, W.tup [host, port], a.handler.getD W.none]
  withX W (← now W "logging._lock") fun _ => W.setattr "abort" self (W.int 0)
  W.setattr "timeout" self (W.int 1)
  W.setattr "ready" self (a.ready.getD W.none)
  W.setattr "verify" self (a.verify.getD W.none)
/-- Lib/logging/config.py:1043-1054 -/
def serve (n : Nat) : O → M U O Unit := fun self => do
  do_ W "import select" []
  whileX W (fun abort => do
    if (← W.truth abort) = true then return .inr () else
    let fd ← W.call "_.fileno()" [← W.attr "socket" self]
    let (rd, _, _) ← W.triple (← W.call "select.select(_, _, _, _)" [W.lst [fd], W.lst [], W.lst [], ← W.attr "timeout" self])
    if (← W.truth rd) = true then do_ W "_.handle_request()" [self]
    return .inl (← withX W (← now W "logging._lock") fun _ => W.attr "abort" self)) n (W.int 0)
  do_ W "_.server_close()" [self]
/-- Lib/logging/config.py:1058-1064 -/
def threadInit : O × O × O × O × O → M U O Unit := fun (self, rcvr, hdlr, port, verify) => do
  do_ W "super().__init__()" [self]
  W.setattr "rcvr" self rcvr
  W.setattr "hdlr" self hdlr
  W.setattr "port" self port
  W.setattr "verify" self verify
  W.setattr "ready" self (← W.call "threading.Event()" [])
/-- Lib/logging/config.py:1066-1081 -/
def threadRun : O → M U O Unit := fun self => do
  let server ← tryX (do
      let r ← W.attr "rcvr" self
      let p ← W.attr "port" self
      let h ← W.attr "hdlr" self
      let y ← W.attr "ready" self
      let v ← W.attr "verify" self
      W.call "_(port=_, handler=_, ready=_, verify=_)" [r, p, h, y, v])
    (onAll fun e => do
      do_ W "_.set()" [← W.attr "ready" self]
      raise e)
  if (← W.test "_ == _" [← W.attr "port" self, W.int 0]) = true then W.setattr "port" self (← idx W (← W.attr "server_address" server) (W.int 1))
  do_ W "_.set()" [← W.attr "ready" self]
  withX W (← now W "logging._lock") fun _ => do_ W "_listener = _" [server]
  do_ W "_.serve_until_stopped()" [server]
/-- Lib/logging/config.py:1085-1093 -/
def stopListening : Unit → M U O Unit := fun _ => do
  withX W (← now W "logging._lock") fun _ => do
    if (← W.truth (← now W "_listener")) = true then
      W.setattr "abort" (← now W "_listener") (W.int 1)
      do_ W "_listener = None" []
end
end PyLean.TextLibs.Lf
