import PyLean.TextLibs.Lf.Dict
import PyLean.TextLibs.Lh.WrongDefs

/-! Functions that one could write in place of those of Lib/logging/config.py, each with one mistake of meaning. They are refuted in Lf/Wrong*.lean. -/

namespace PyLean.TextLibs.Lf

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (now onAll failF)
open PyLean.TextLibs.Op (fmt over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- `fileConfig` that clears the handlers before the formatters are made, so that a bad formatter leaves no handler -/
def clearEarly : FileArgs O → M U O Unit := fun a => do
  do_ W "import configparser" []
  if (← W.test "isinstance(_, str)" [a.fname]) = true then
    if (← asks W "os.path.exists(_)" [a.fname]) = false then
      fail W "FileNotFoundError" ((← W.text a.fname) ++ cs " doesn't exist")
    else if (← asks W "os.path.getsize(_)" [a.fname]) = false then
      fail W "RuntimeError" ((← W.text a.fname) ++ cs " is an empty file")
  let cp ← readConfig W a.fname (a.defaults.getD W.none) (a.encoding.getD W.none)
  withX W (← now W "logging._lock") fun _ => do
    do_ W "_clearExistingHandlers()" []
    let formatters ← W.call "_create_formatters(_)" [cp]
    let handlers ← W.call "_install_handlers(_, _)" [cp, formatters]
    do_ W "_install_loggers(_, _, _)" [cp, handlers, a.disable.getD (W.bool true)]
/-- `_resolve` that gives what the whole name imports, without a look at attributes -/
def importOnly : O → M U O O := fun name => W.call "__import__(_)" [name]
/-- `_handle_existing_loggers` that disables the children too -/
def disableAll (n : Nat) : O × O × O → M U O Unit := fun (existing, _, disable) => do
  let root ← now W "logging.root"
  over W n existing () fun _ log => do W.setattr "disabled" (← idx W (← W.attr "loggerDict" (← W.attr "manager" root)) log) disable
/-- `_install_loggers` that takes the names of the existing loggers last, so that it disables what it has set -/
def namesLate (n : Nat) : O × O × O → M U O Unit := fun (cp, handlers, disable) => do
  let l ← idx W (← idx W cp (W.s "loggers")) (W.s "keys")
  let l ← W.call "list(_)" [← splitKeys W l]
  do_ W "_.remove(_)" [l, W.s "root"]
  let sect ← idx W cp (W.s "logger_root")
  let root ← now W "logging.root"
  giveLevel W sect root
  dropHandlers W n root
  giveHandlers W n sect root handlers
  let children ← W.call "[]" []
  let empty ← W.call "[]" []
  over W n l () fun _ log => oneLogger W n cp handlers empty children log
  do_ W "_handle_existing_loggers(_, _, _)" [← loggerNames W root, children, disable]
/-- `_clearExistingHandlers` that gives the list itself to `shutdown`, not a copy -/
def clearItself : Unit → M U O Unit := fun _ => do
  do_ W "_.clear()" [← now W "logging._handlers"]
  do_ W "logging.shutdown(_)" [← now W "logging._handlerList"]
  do_ W "del _[:]" [← now W "logging._handlerList"]
/-- `valid_ident` that says False in place of the exception -/
def identFalse : O → M U O O := fun x => do return W.bool (← asks W "IDENTIFIER.match(_)" [x])
/-- `convert_with_key` that stores the value in any case -/
def storeAlways : O × O × O × Option O → M U O O := fun (self, key, value, _) => do
  let r ← W.call "_.convert(_)" [← W.attr "configurator" self, value]
  do_ W "_[_] = _" [self, key, r]
  if (← isOurs W r) = true then
    W.setattr "parent" r self
    W.setattr "key" r key
  return r
/-- `ConvertingDict.pop` that lets the converted value be stored, so that the key is there again -/
def popStores : O × O × Option O → M U O O := fun (self, key, d) => do W.call "_.convert_with_key(_, _)" [self, key, ← W.call "dict.pop(_, _, _)" [self, key, d.getD W.none]]
/-- `ConvertingDict.get` that does not convert a default -/
def getPlain : O × O × Option O → M U O O := fun (self, key, d) => do
  let v ← W.call "dict.get(_, _, _)" [self, key, d.getD W.none]
  if W.isNone v = true then return v else W.call "_.convert_with_key(_, _)" [self, key, v]
/-- `resolve` that does not take an ImportError of the first import -/
def resolveBare (n : Nat) : O × O → M U O O := fun (self, x) => do
  let name ← W.call "_.split(_)" [x, W.s "."]
  let used ← W.call "_.pop(_)" [name, W.int 0]
  let found ← W.call "_.importer(_)" [self, used]
  let r ← over W n name (used, found) fun (used, found) frag => do
    let used ← W.call "_ += _" [used, ← W.call "_ + _" [W.s ".", frag]]
    return (used, ← attrOrImport W (fun u => do_ W "_.importer(_)" [self, u]) found used frag)
  return r.2
/-- `cfg_convert` that gives the item of the first word and does not look at the rest -/
def firstWord : O × O → M U O O := fun (self, value) => do
  let m ← W.call "_.match(_)" [← W.attr "WORD_PATTERN" self, value]
  if W.isNone m = true then failF W "ValueError" "Unable to convert %r" value else
  let _ ← after_ W value m
  let c ← W.attr "config" self
  idx W c (← group W m)
/-- `convert` that does not know a str with a prefix -/
def convertBoxes : O × O → M U O O := fun (self, v) => do
  if (← isPlain W v "isinstance(_, ConvertingDict)" "isinstance(_, dict)") = true then wrap W self v "ConvertingDict(_)"
  else if (← isPlain W v "isinstance(_, ConvertingList)" "isinstance(_, list)") = true then wrap W self v "ConvertingList(_)"
  else if (← isPlainTuple W v) = true then wrap W self v "ConvertingTuple(_)"
  else return v
/-- `configure_custom` that sets no attributes -/
def customBare (n : Nat) : O × O → M U O O := fun (self, config) => do
  let c ← W.call "_.pop(_)" [config, W.s "()"]
  let c ← if (← W.test "callable(_)" [c]) = false then W.call "_.resolve(_)" [self, c] else pure c
  W.call "_(**_)" [c, ← identKeys W n config]
/-- `configure` that does the full configuration also when `incremental` is true -/
def alwaysFull (n : Nat) : O → M U O Unit := fun self => do
  let config ← W.attr "config" self
  if (← isIn W (W.s "version") config) = false then fail W "ValueError" (cs "dictionary doesn't specify a version") else
  if (← W.test "_ != _" [← idx W config (W.s "version"), W.int 1]) = true then failF W "ValueError" "Unsupported version: %s" (← idx W config (W.s "version")) else
  let _ ← W.call "_.pop(_, _)" [config, W.s "incremental", W.bool false]
  let empty ← W.call "{}" []
  withX W (← now W "logging._lock") fun _ => full W n self config empty
/-- `configure_filter` without custom filters -/
def filterPlain : O × O → M U O O := fun (_, config) => do W.call "logging.Filter(_)" [← part W config "name" (W.s "")]
/-- `add_filters` that takes each filter for a name -/
def filtersByName (n : Nat) : O × O × O → M U O Unit := fun (self, x, filters) => do
  over W n filters () fun _ f => orBad W (do do_ W "_.addFilter(_)" [x, ← named W self "filters" f]) "Unable to add filter %r" f
/-- `_configure_queue_handler` that starts the listener -/
def queueStarts : O × O × O → M U O O := fun a => do
  let h ← queueHandler W a
  do_ W "_.start()" [← W.attr "listener" h]
  return h
/-- `common_logger_config` that removes the old handlers only if the config names some -/
def dropIfNamed (n : Nat) : O × O × O × Option O → M U O Unit := fun (self, logger, config, inc) => do
  let level ← part W config "level" W.none
  if W.isNone level = false then do_ W "_.setLevel(_)" [logger, ← W.call "logging._checkLevel(_)" [level]]
  if (← W.truth (inc.getD (W.bool false))) = false then
    let handlers ← part W config "handlers" W.none
    if (← W.truth handlers) = true then
      dropHandlers W n logger
      do_ W "_.add_handlers(_, _)" [self, logger, handlers]
    let filters ← part W config "filters" W.none
    if (← W.truth filters) = true then do_ W "_.add_filters(_, _)" [self, logger, filters]
/-- `configure_logger` that leaves a disabled logger disabled -/
def staysDisabled : O × O × O × Option O → M U O Unit := fun (self, name, config, inc) => do
  let logger ← W.call "logging.getLogger(_)" [name]
  do_ W "_.common_logger_config(_, _, _)" [self, logger, config, inc.getD (W.bool false)]
  let p ← part W config "propagate" W.none
  if W.isNone p = false then W.setattr "propagate" logger p
/-- `configure_root` that enables the root logger -/
def rootEnabled : O × O × Option O → M U O Unit := fun (self, config, inc) => do
  let root ← W.call "logging.getLogger()" []
  do_ W "_.common_logger_config(_, _, _)" [self, root, config, inc.getD (W.bool false)]
  W.setattr "disabled" root (W.bool false)
/-- `listen` that starts the thread -/
def listenStarts : Option O × Option O → M U O O := fun a => do
  let t ← listen W a
  do_ W "_.start()" [t]
  return t
/-- `handle` that takes what the first `recv` gives for the whole -/
def takeFirst : O → M U O Unit := fun self =>
  tryX (do
      let conn ← W.attr "connection" self
      let chunk ← W.call "_.recv(_)" [conn, W.int 4]
      if (← W.num "len(_)" [chunk]) = 4 then
        let size ← idx W (← W.call "struct.unpack(_, _)" [W.s ">L", chunk]) (W.int 0)
        takeChunk W self (← W.call "_.recv(_)" [← W.attr "connection" self, size]))
    (on W "OSError" fun e => do if (← W.test "_ != _" [← W.attr "errno" e, W.glob "RESET_ERROR"]) = true then raise e)
/-- `run` that sets `ready` only when `_listener` is there -/
def readyLast : O → M U O Unit := fun self => do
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
  withX W (← now W "logging._lock") fun _ => do_ W "_listener = _" [server]
  do_ W "_.set()" [← W.attr "ready" self]
  do_ W "_.serve_until_stopped()" [server]
/-- `stopListening` that keeps the name of the server -/
def stopKeeps : Unit → M U O Unit := fun _ => do
  withX W (← now W "logging._lock") fun _ => do
    if (← W.truth (← now W "_listener")) = true then W.setattr "abort" (← now W "_listener") (W.int 1)
/-- `_create_formatters` that keeps each formatter under the name of its section -/
def bySection (n : Nat) : O → M U O O := fun cp => do
  let l ← idx W (← idx W cp (W.s "formatters")) (W.s "keys")
  if (← W.num "len(_)" [l]) = 0 then W.call "{}" [] else
  let l ← splitKeys W l
  let formatters ← W.call "{}" []
  over W n l () fun _ form => do oneFormatter W cp formatters (← fmt W "formatter_%s" form)
  return formatters
/-- `_install_handlers` that forgets the targets of the MemoryHandlers -/
def noTargets (n : Nat) : O × O → M U O O := fun (cp, formatters) => do
  let l ← idx W (← idx W cp (W.s "handlers")) (W.s "keys")
  if (← W.num "len(_)" [l]) = 0 then W.call "{}" [] else
  let l ← splitKeys W l
  let handlers ← W.call "{}" []
  let fixups ← W.call "[]" []
  over W n l () fun _ hand => oneHandler W cp formatters handlers fixups hand
  return handlers
/-- `ConvertingMixin.convert` that sets the parent of a value that is not converted too -/
def parentAlways : O × O → M U O O := fun (self, value) => do
  let r ← W.call "_.convert(_)" [← W.attr "configurator" self, value]
  if (← isOurs W r) = true then W.setattr "parent" r self
  return r
/-- `ConvertingList.pop` that takes the first item if no index is given -/
def popFirst : O × Option O → M U O O := fun (self, i) => do W.call "_.convert(_)" [self, ← W.call "list.pop(_, _)" [self, i.getD (W.int 0)]]
/-- `ConvertingTuple.__getitem__` that tries to store the converted item in the tuple -/
def tupleStores : O × O → M U O O := fun (self, key) => do W.call "_.convert_with_key(_, _)" [self, key, ← W.call "tuple.__getitem__(_, _)" [self, key]]
/-- `as_tuple` that makes a tuple of everything, so that a host name becomes its letters -/
def tupleAll : O × O → M U O O := fun (_, v) => W.call "tuple(_)" [v]
/-- `_is_queue_like_object` that asks for `put_nowait` only -/
def putOnly : O → M U O O := fun x => do
  if (← W.test "isinstance(_, (queue.Queue, queue.SimpleQueue))" [x]) = true then return W.bool true else
  do_ W "from multiprocessing.queues import Queue" []
  if (← W.test "isinstance(_, Queue)" [x]) = true then return W.bool true else
  return W.bool (← W.test "callable(_)" [← W.call "getattr(_, 'put_nowait', None)" [x]])
/-- `configure_formatter` that tries `fmt` after each TypeError, whatever its text says -/
def fmtAlways : O × O → M U O O := fun (self, config) => do
  if (← isIn W (W.s "()") config) = true then
    let factory ← idx W config (W.s "()")
    tryX (W.call "_.configure_custom(_)" [self, config]) (on W "TypeError" fun _ => do
      do_ W "_[_] = _" [config, W.s "fmt", ← W.call "_.pop(_)" [config, W.s "format"]]
      do_ W "_[_] = _" [config, W.s "()", factory]
      W.call "_.configure_custom(_)" [self, config])
  else plainFormatter W config
/-- `configure_handler` that gives the handler the name of the formatter, not the formatter -/
def formatterName (n : Nat) : O × O → M U O O := fun (self, config) => do
  let copy ← W.call "dict(_)" [config]
  let f ← W.call "_.pop(_, _)" [config, W.s "formatter", W.none]
  let level ← W.call "_.pop(_, _)" [config, W.s "level", W.none]
  let filters ← W.call "_.pop(_, _)" [config, W.s "filters", W.none]
  let factory ← factoryOf W n self config copy
  let kw ← identKeys W n config
  finish W n self config f level filters (← makeIt W factory kw)
/-- `add_handlers` that passes over the names that are not there -/
def skipUnknown (n : Nat) : O × O × O → M U O Unit := fun (self, logger, handlers) => do
  over W n handlers () fun _ h => tryX (do do_ W "_.addHandler(_)" [logger, ← named W self "handlers" h]) (on W "Exception" fun _ => return ())
/-- `serve_until_stopped` that closes the server before it serves -/
def closeFirst (n : Nat) : O → M U O Unit := fun self => do
  do_ W "_.server_close()" [self]
  serve W n self
/-- `ConfigSocketReceiver.__init__` that does not look at the family of the address, so that a host with only an IPv6 address fails -/
def onlyInet : O × RecvArgs O → M U O Unit := fun (self, a) => do
  do_ W "ThreadingTCPServer.__init__(_, _, _)" [self, W.tup [a.host.getD (W.s "localhost"), a.port.getD (W.int 9030)], a.handler.getD W.none]
  withX W (← now W "logging._lock") fun _ => W.setattr "abort" self (W.int 0)
  W.setattr "timeout" self (W.int 1)
  W.setattr "ready" self (a.ready.getD W.none)
  W.setattr "verify" self (a.verify.getD W.none)
end
end PyLean.TextLibs.Lf
