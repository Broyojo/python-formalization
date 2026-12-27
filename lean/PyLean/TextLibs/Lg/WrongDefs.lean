import PyLean.TextLibs.Lg.Tape

/-! Functions that a reader of Lib/logging/__init__.py could take for the right ones. Lg/Wrong*.lean shows that none of them fulfils the statement of the function that it is made after. -/

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join oneOf over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- `getLevelName` that takes an empty name for none -/
def levelTruth : O → M U O O := fun level => do
  let r ← W.call "_.get(_)" [W.glob "_levelToName", level]
  if (← W.truth r) = true then return r else
  let r ← W.call "_.get(_)" [W.glob "_nameToLevel", level]
  if (← W.truth r) = true then return r else W.call "_ % _" [W.s "Level %s", level]
/-- `_prepareFork` that gives the lock back also after a success -/
def prepareGive : Unit → M U O Unit := fun _ => do do_ W "_.acquire()" [W.glob "_lock"]; do_ W "_.release()" [W.glob "_lock"]
/-- `_prepareFork` that does not release after an exception -/
def prepareKeep : Unit → M U O Unit := fun _ => do_ W "_.acquire()" [W.glob "_lock"]
/-- `getMessage` that formats without arguments too, so that `100%` fails -/
def messageAlways : O → M U O O := fun self => do
  let m ← W.call "str(_)" [← W.attr "msg" self]
  W.call "_ % _" [m, ← W.attr "args" self]
/-- `format` that formats the exception each time and does not keep the text -/
def formatFresh : O × O → M U O O := fun (self, r) => do
  W.setattr "message" r (← W.call "_.getMessage()" [r])
  if (← asks W "_.usesTime()" [self]) = true then W.setattr "asctime" r (← W.call "_.formatTime(_, _)" [self, r, ← W.attr "datefmt" self])
  let t ← W.call "_.formatMessage(_)" [self, r]
  let t ← if (← W.truth (← W.attr "exc_info" r)) = true then do W.call "_ + _" [t, ← W.call "_.formatException(_)" [self, ← W.attr "exc_info" r]] else pure t
  if (← W.truth (← W.attr "stack_info" r)) = true then W.call "_ + _" [t, ← W.call "_.formatStack(_)" [self, ← W.attr "stack_info" r]] else return t
/-- `Filter.filter` that takes `ab` for a name below `a` -/
def filterPrefix : O × O → M U O O := fun (self, r) => do
  if (← asks W "_ == _" [← W.attr "nlen" self, W.int 0]) = true then return W.bool true else
  if (← asks W "_ == _" [← W.attr "name" self, ← W.attr "name" r]) = true then return W.bool true else
  return W.bool ((← W.num "_.find(_, _, _)" [← W.attr "name" r, ← W.attr "name" self, W.int 0, ← W.attr "nlen" self]) == 0)
/-- `Filterer.filter` where a record that a filter gives does not reach the filters after it: only the result is it -/
def filterFirst (n : Nat) : O × O → M U O O := fun (self, r) => do
  let it ← W.call "iter(_)" [← W.attr "filters" self]
  whileX W (fun last => do
    match ← W.next it with
    | none => return .inr last
    | some f =>
      let x ← if (← W.test "hasattr(_, 'filter')" [f]) = true then W.call "_.filter(_)" [f, r] else W.call "_(_)" [f, r]
      if (← W.truth x) = false then return .inr (W.bool false) else if (← W.test "isinstance(_, LogRecord)" [x]) = true then return .inl x else return .inl last) n r
/-- `Filterer.filter` that gives True in place of the record -/
def filterTrue (n : Nat) : O × O → M U O O := fun a => do let r ← filtererFilter W n a; if (← W.truth r) = true then return W.bool true else return r
/-- `Handler.handle` that does not give the lock back after an exception of `emit` -/
def handleLeak : O × O → M U O O := fun (self, r) => do
  let rv ← W.call "_.filter(_)" [self, r]
  let r ← if (← W.test "isinstance(_, LogRecord)" [rv]) = true then pure rv else pure r
  if (← W.truth rv) = true then
    let l ← W.attr "lock" self
    do_ W "_.__enter__()" [l]
    do_ W "_.emit(_)" [self, r]
    do_ W "_.__exit__()" [l]
  return rv
/-- `Handler.handle` that emits the old record where a filter gave a new one -/
def handleOld : O × O → M U O O := fun (self, r) => do
  let rv ← W.call "_.filter(_)" [self, r]
  let _ ← W.test "isinstance(_, LogRecord)" [rv]
  if (← W.truth rv) = true then withX W (← W.attr "lock" self) fun _ => do_ W "_.emit(_)" [self, r]
  return rv
/-- `Handler.__init__` that is in the list for `shutdown` before the level is checked -/
def handlerEarly : O × Option O → M U O Unit := fun (self, level) => do
  do_ W "Filterer.__init__(_)" [self]
  W.setattr "_name" self W.none
  do_ W "_addHandlerRef(_)" [self]
  putLevel W "level" self (level.getD (W.int 0))
  W.setattr "formatter" self W.none
  W.setattr "_closed" self (W.bool false)
  do_ W "_.createLock()" [self]
/-- `StreamHandler.setStream` that gives the new stream -/
def setStreamNew : O × O → M U O O := fun (self, st) => do let r ← setStream W (self, st); return if W.isNone r = true then r else st
/-- `FileHandler.__init__` that sets the handler up before the file is opened -/
def fileFirst : O × FileArgs O → M U O Unit := fun (self, a) => do
  do_ W "StreamHandler.__init__(_, _)" [self, W.none]
  fileInit W (self, a)
/-- `FileHandler.emit` that opens the file again after `close`, also with the mode `w`, so that what was written is lost -/
def fileReopen : O × O → M U O Unit := fun (self, r) => do
  if W.isNone (← W.attr "stream" self) = true then W.setattr "stream" self (← W.call "_._open()" [self])
  if (← W.truth (← W.attr "stream" self)) = true then do_ W "StreamHandler.emit(_, _)" [self, r]
/-- `FileHandler.close` that does not close the stream after an exception of the flush -/
def fileNoFinally : O → M U O Unit := fun self => do
  withX W (← W.attr "lock" self) fun _ => do
    if (← W.truth (← W.attr "stream" self)) = true then
      do_ W "_.flush()" [self]
      let t ← W.attr "stream" self
      W.setattr "stream" self W.none
      if (← W.test "hasattr(_, 'close')" [t]) = true then do_ W "_.close()" [t]
    do_ W "StreamHandler.close(_)" [self]
/-- `shutdown` that releases only a lock that it has got -/
def shutTidy (n : Nat) : Option O → M U O Unit := fun l => do
  let l ← W.call "reversed(_)" [← W.call "_[:]" [l.getD (W.glob "_handlerList")]]
  over W n l () fun _ wr => tryX (do
    let x ← W.call "_()" [wr]
    if (← W.truth x) = true then
      do_ W "_.acquire()" [x]
      finallyX (tryX (do
        if (← asks W "getattr(_, 'flushOnClose', True)" [x]) = true then do_ W "_.flush()" [x]
        do_ W "_.close()" [x]) (onAny W ["OSError", "ValueError"] fun _ => pure ())) (do_ W "_.release()" [x])) (onAll fun e => do if (← nowIs W "raiseExceptions") = true then raise e)
/-- `Manager.getLogger` that puts the parents right before the children -/
def getParentsFirst : O × O → M U O O := fun (self, name) => do
  if (← W.test "isinstance(_, str)" [name]) = false then fail W "TypeError" (cs "A logger name must be a string") else
  locked W do
    if (← W.test "_ in _" [name, ← W.attr "loggerDict" self]) = true then
      let r ← W.call "_[_]" [← W.attr "loggerDict" self, name]
      if (← W.test "isinstance(_, PlaceHolder)" [r]) = true then
        let l ← newLogger W self name
        do_ W "_._fixupParents(_)" [self, l]
        do_ W "_._fixupChildren(_, _)" [self, r, l]
        return l
      else return r
    else
      let l ← newLogger W self name
      do_ W "_._fixupParents(_)" [self, l]
      return l
/-- `_fixupParents` that finds two dots side by side: the next dot is looked for before `i`, not before `i - 1`. -/
def parentsAll (n : Nat) : O × O → M U O Unit := fun (self, l) => do
  let name ← W.attr "name" l
  let i ← W.num "_.rfind(_)" [name, W.s "."]
  let rv ← whileX W (fun (x : Int × O) => do
    if (← andM (return decide (0 < x.1)) (do return !(← W.truth x.2))) = true then
      let rv ← parentStep W self l x.2 (← W.call "_[:_]" [name, W.int x.1])
      return .inl (← W.num "_.rfind(_, _, _)" [name, W.s ".", W.int 0, W.int x.1], rv)
    else return .inr x.2) n (i, W.none)
  let rv ← if (← W.truth rv) = false then W.attr "root" self else pure rv
  W.setattr "parent" l rv
/-- `_fixupChildren` that compares the name of the child, not of its parent -/
def childrenOwn (n : Nat) : O × O × O → M U O Unit := fun (_, ph, l) => do
  let name ← W.attr "name" l
  let k ← W.num "len(_)" [name]
  over W n (← W.call "_.keys()" [← W.attr "loggerMap" ph]) () fun _ c => do
    if (← W.test "_ != _" [← W.call "_[:_]" [← W.attr "name" c, W.int k], name]) = true then
      W.setattr "parent" l (← W.attr "parent" c)
      W.setattr "parent" c l
/-- `isEnabledFor` that asks the cache before it looks whether the logger is disabled -/
def enabledCacheFirst : O × O → M U O O := fun (self, level) => do
  let b ← W.call "_[_]" [← W.attr "_cache" self, level]
  if (← W.truth (← W.attr "disabled" self)) = true then return W.bool false else return b
/-- `isEnabledFor` that does not look at `disable` of the manager -/
def enabledNoManager : O × O → M U O O := fun (self, level) => do
  if (← W.truth (← W.attr "disabled" self)) = true then return W.bool false else
  tryX (do W.call "_[_]" [← W.attr "_cache" self, level]) (on W "KeyError" fun _ => locked W do
    let b ← W.call "_ >= _" [level, ← W.call "_.getEffectiveLevel()" [self]]
    do_ W "_[_] = _" [← W.attr "_cache" self, level, b]
    return b)
/-- `callHandlers` that takes a logger whose handlers all have a higher level for one without handlers, so that `lastResort` gets the record -/
def callCounted (n : Nat) : O × O → M U O Unit := fun (self, r) => do
  let f ← whileX W (fun (x : O × Int) => do
    if (← W.truth x.1) = false then return .inr x.2
    else
      let f ← over W n (← W.attr "handlers" x.1) x.2 fun f h => do
        let l ← W.attr "levelno" r
        if (← W.test "_ >= _" [l, ← W.attr "level" h]) = true then do do_ W "_.handle(_)" [h, r]; return f + 1 else return f
      if (← W.truth (← W.attr "propagate" x.1)) = false then return .inr f else return .inl (← W.attr "parent" x.1, f)) n (self, 0)
  if f = 0 then noHandlers W self r
/-- `getEffectiveLevel` that does not go up -/
def ownLevel : O → M U O O := fun self => W.attr "level" self
/-- `getChildren` with the children that are more than one level below -/
def childrenDeep (n : Nat) : O → M U O O := fun self => do
  let d ← W.attr "loggerDict" (← W.attr "manager" self)
  locked W do
    let l ← over W n (← W.call "_.values()" [d]) [] fun r x => do if (← andM (W.test "isinstance(_, Logger)" [x]) (do return W.same (← W.attr "parent" x) self)) = true then return r ++ [x] else return r
    W.call "set(_)" [W.lst l]
/-- `Logger.log` that is silent for a level that is no int -/
def logQuiet : O × O × O × O × O → M U O Unit := fun (self, level, msg, args, kw) => do
  if (← W.test "isinstance(_, int)" [level]) = true then if (← asks W "_.isEnabledFor(_)" [self, level]) = true then do_ W "_._log(_, _, _, **_)" [self, level, msg, args, kw]
/-- `basicConfig` that looks for arguments that it does not know before it changes anything -/
def configFirst (n : Nat) : O → M U O Unit := fun kw => locked W do
  if (← W.truth kw) = true then failF W "ValueError" "Unrecognised argument(s): %s" (← join W ", " (← W.call "_.keys()" [kw]))
  basicConfig W n kw
/-- `basicConfig` that adds its handler to those that are there -/
def configAdds (n : Nat) : O → M U O Unit := fun kw => locked W do
  let force ← pop W kw "force" (W.bool false)
  let encoding ← pop W kw "encoding" W.none
  let errors ← pop W kw "errors" (W.s "backslashreplace")
  if (← W.truth force) = true then dropAll W n
  configure W n kw encoding errors
/-- `captureWarnings(True)` that keeps `showwarning` each time, so that the second call loses the first one -/
def captureTwice : O → M U O Unit := fun c => do
  if (← W.truth c) = true then
    do_ W "_warnings_showwarning = _" [← W.attr "showwarning" (W.glob "warnings")]
    W.setattr "showwarning" (W.glob "warnings") (W.glob "_showwarning")
  else captureWarnings W (W.bool false)
/-- `_log` that lets the ValueError for another number of items than four go on -/
def logStrict : O × LogArgs O → M U O Unit := fun (self, a) => do
  if (← nowIs W "_srcfile") = true then
    let c ← W.call "_.findCaller(_, _)" [self, a.stackInfo.getD (W.bool false), a.stacklevel.getD (W.int 1)]
    if (← W.items c).length ≠ 4 then fail W "ValueError" (cs "not enough values to unpack") else logLow W (self, a)
  else logLow W (self, a)
/-! Other constants than the ones of the constant bodies -/
def lineOf : O × O → M U O O := fun _ => return W.s "\n"
def emitOther : O × O → M U O Unit := fun _ => fail W "NotImplementedError" (cs "emit must be implemented")
def noStack : O × O → M U O O := fun _ => return W.s ""
def nullTrue : O × O → M U O O := fun _ => return W.bool true
def reduceName : O → M U O O := fun self => do return W.tup [W.glob "getLogger", W.tup [← W.attr "name" self]]
end
end PyLean.TextLibs.Lg
