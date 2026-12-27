import PyLean.TextLibs.Lg.Base

/-! Lib/logging/__init__.py:789-1294, 2256-2316, CPython 3.15.2: filters and handlers -/

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join oneOf over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- Lib/logging/__init__.py:789-798 -/
def filterInit : O × Option O → M U O Unit := fun (self, name) => do
  let name := name.getD (W.s "")
  W.setattr "name" self name
  W.setattr "nlen" self (W.int (← W.num "len(_)" [name]))
/-- Lib/logging/__init__.py:803-816 -/
def nameFilter : O × O → M U O O := fun (self, record) => do
  if (← asks W "_ == _" [← W.attr "nlen" self, W.int 0]) = true then return W.bool true
  else
    let a ← W.attr "name" self
    if (← asks W "_ == _" [a, ← W.attr "name" record]) = true then return W.bool true
    else
      let r ← W.attr "name" record
      let a ← W.attr "name" self
      if (← W.num "_.find(_, _, _)" [r, a, W.int 0, ← W.attr "nlen" self]) ≠ 0 then return W.bool false
      else
        let r ← W.attr "name" record
        W.call "_ == _" [← W.call "_[_]" [r, ← W.attr "nlen" self], W.s "."]
/-- Lib/logging/__init__.py:823-827 -/
def filtererInit : O → M U O Unit := fun self => do W.setattr "filters" self (← W.call "[]" [])
/-- Lib/logging/__init__.py:829-834 -/
def addFilter : O × O → M U O Unit := fun (self, f) => do
  if (← W.test "_ in _" [f, ← W.attr "filters" self]) = false then do_ W "_.append(_)" [← W.attr "filters" self, f]
/-- Lib/logging/__init__.py:836-841 -/
def removeFilter : O × O → M U O Unit := fun (self, f) => do
  if (← W.test "_ in _" [f, ← W.attr "filters" self]) = true then do_ W "_.remove(_)" [← W.attr "filters" self, f]
/-- Lib/logging/__init__.py:868-876, one filter with the record so far. `.inr`: the filter said no. -/
def filterStep (f record : O) : M U O (O ⊕ Unit) := do
  let r ← if (← W.test "hasattr(_, 'filter')" [f]) = true then W.call "_.filter(_)" [f, record] else W.call "_(_)" [f, record]
  if (← W.truth r) = false then return .inr ()
  else if (← W.test "isinstance(_, LogRecord)" [r]) = true then return .inl r else return .inl record
/-- Lib/logging/__init__.py:843-877 -/
def filtererFilter (n : Nat) : O × O → M U O O := fun (self, record) => do
  let it ← W.call "iter(_)" [← W.attr "filters" self]
  whileX W (fun record => do
    match ← W.next it with
    | none => return .inr record
    | some f => match ← filterStep W f record with
      | .inl record => return .inl record
      | .inr _ => return .inr (W.bool false)) n record
/-- Lib/logging/__init__.py:886-900 -/
def removeRef : O → M U O Unit := fun wr => do
  if (← andM (W.truth (W.glob "_lock")) (W.truth (W.glob "_handlerList"))) = true then
    locked W (tryX (do_ W "_.remove(_)" [W.glob "_handlerList", wr]) (on W "ValueError" fun _ => return ()))
/-- Lib/logging/__init__.py:902-907 -/
def addRef : O → M U O Unit := fun x => locked W do do_ W "_.append(_)" [W.glob "_handlerList", ← W.call "weakref.ref(_, _)" [x, W.glob "_removeHandlerRef"]]
/-- Lib/logging/__init__.py:910-915 -/
def handlerByName : O → M U O O := fun name => W.call "_.get(_)" [W.glob "_handlers", name]
/-- Lib/logging/__init__.py:918-922 -/
def handlerNames : Unit → M U O O := fun _ => W.call "frozenset(_)" [W.glob "_handlers"]

/-! ### Handler -/

/-- Lib/logging/__init__.py:934-946 -/
def handlerInit : O × Option O → M U O Unit := fun (self, level) => do
  do_ W "Filterer.__init__(_)" [self]
  W.setattr "_name" self W.none
  putLevel W "level" self (level.getD (W.int 0))
  W.setattr "formatter" self W.none
  W.setattr "_closed" self (W.bool false)
  do_ W "_addHandlerRef(_)" [self]
  do_ W "_.createLock()" [self]
/-- `return self.n`: Lib/logging/__init__.py:948-949 for `_name` -/
def getAttr (n : String) : O → M U O O := fun self => W.attr n self
/-- `self.n = x`: Lib/logging/__init__.py:1033-1037 for `formatter` -/
def setAttr_ (n : String) : O × O → M U O Unit := fun (self, x) => W.setattr n self x
/-- Lib/logging/__init__.py:951-957 -/
def setName : O × O → M U O Unit := fun (self, name) => locked W do
  if (← W.test "_ in _" [← W.attr "_name" self, W.glob "_handlers"]) = true then do_ W "del _[_]" [W.glob "_handlers", ← W.attr "_name" self]
  W.setattr "_name" self name
  if (← W.truth name) = true then do_ W "_[_] = _" [W.glob "_handlers", name, self]
/-- Lib/logging/__init__.py:961-966 -/
def createLock : O → M U O Unit := fun self => do
  W.setattr "lock" self (← W.call "threading.RLock()" [])
  do_ W "_register_at_fork_reinit_lock(_)" [self]
/-- Lib/logging/__init__.py:968-969 -/
def forkReinit : O → M U O Unit := fun self => do do_ W "_._at_fork_reinit()" [← W.attr "lock" self]
/-- `if self.lock: self.lock.n()`: Lib/logging/__init__.py:971-976, 978-983 -/
def lockDo (n : String) : O → M U O Unit := fun self => do if (← W.truth (← W.attr "lock" self)) = true then do_ W n [← W.attr "lock" self]
/-- Lib/logging/__init__.py:985-989 -/
def setLevel : O × O → M U O Unit := fun (self, level) => putLevel W "level" self level
/-- Lib/logging/__init__.py:991-1002 -/
def handlerFormat : O × O → M U O O := fun (self, record) => do
  let f ← if (← W.truth (← W.attr "formatter" self)) = true then W.attr "formatter" self else pure (W.glob "_defaultFormatter")
  W.call "_.format(_)" [f, record]
/-- Lib/logging/__init__.py:1004-1012 -/
def noEmit : O × O → M U O Unit := fun _ => fail W "NotImplementedError" (cs "emit must be implemented by Handler subclasses")
/-- Lib/logging/__init__.py:1014-1031 -/
def handlerHandle : O × O → M U O O := fun (self, record) => do
  let rv ← W.call "_.filter(_)" [self, record]
  let record ← if (← W.test "isinstance(_, LogRecord)" [rv]) = true then pure rv else pure record
  if (← W.truth rv) = true then withX W (← W.attr "lock" self) fun _ => do_ W "_.emit(_)" [self, record]
  return rv
/-- Lib/logging/__init__.py:1039-1046 -/
def noFlush : O → M U O Unit := fun _ => return ()
/-- Lib/logging/__init__.py:1048-1061 -/
def handlerClose : O → M U O Unit := fun self => locked W do
  W.setattr "_closed" self (W.bool true)
  if (← andM (do W.truth (← W.attr "_name" self)) (do W.test "_ in _" [← W.attr "_name" self, W.glob "_handlers"])) = true then
    do_ W "del _[_]" [W.glob "_handlers", ← W.attr "_name" self]
/-- `sys.stderr.write(x)`; the stream is looked up before the text is made. -/
def errWrite (x : M U O O) : M U O Unit := do
  let e ← now W "sys.stderr"
  do_ W "_.write(_)" [e, ← x]
/-- Lib/logging/__init__.py:1084-1086: the first frame from `f` on whose file is not in the directory of the package -/
def userFrame (n : Nat) (f : O) : M U O O := whileX W (fun f => do
  let c ← andM (W.truth f) (do W.test "_ == _" [← W.call "os.path.dirname(_)" [← W.attr "co_filename" (← W.attr "f_code" f)], ← W.call "_[_]" [W.glob "__path__", W.int 0]])
  if c = true then return .inl (← W.attr "f_back" f) else return .inr f) n f
/-- Lib/logging/__init__.py:1094-1104 -/
def tellRecord (record : O) : M U O Unit :=
  tryX (errWrite W do
      let m ← W.repr (← W.attr "msg" record)
      let a ← W.text (← W.attr "args" record)
      return W.str (cs "Message: " ++ m ++ cs "\nArguments: " ++ a ++ cs "\n"))
    (on2 W "RecursionError" (fun e => raise e) "Exception" fun _ => errWrite W do
      return W.s "Unable to print the message and arguments - possible formatting error.\nUse the traceback above to help find the error.\n")
/-- Lib/logging/__init__.py:1078-1104 -/
def tellError (n : Nat) (record exc : O) : M U O Unit := do
  errWrite W (return W.s "--- Logging error ---\n")
  do_ W "traceback.print_exception(_, limit=_, file=_)" [exc, W.none, ← now W "sys.stderr"]
  errWrite W (return W.s "Call stack:\n")
  let f ← userFrame W n (← W.attr "tb_frame" (← W.attr "__traceback__" exc))
  if (← W.truth f) = true then do_ W "traceback.print_stack(_, file=_)" [f, ← now W "sys.stderr"]
  else errWrite W do
    let a ← W.text (← W.attr "filename" record)
    let b ← W.text (← W.attr "lineno" record)
    return W.str (cs "Logged from file " ++ a ++ cs ", line " ++ b ++ cs "\n")
  tellRecord W record
/-- Lib/logging/__init__.py:1063-1108 -/
def handleError (n : Nat) : O × O → M U O Unit := fun (_, record) => do
  if (← andM (nowIs W "raiseExceptions") (nowIs W "sys.stderr")) = true then
    let exc ← W.call "sys.exception()" []
    tryX (tellError W n record exc) (on W "OSError" fun _ => return ())
/-- `getLevelName(self.level)` as a text -/
def levelText (self : O) : M U O O := do W.call "getLevelName(_)" [← W.attr "level" self]
/-- Lib/logging/__init__.py:1110-1112 -/
def handlerRepr : O → M U O O := fun self => do
  let l ← levelText W self
  let c ← W.text (← className W self)
  let l ← W.text l
  return W.str (cs "<" ++ c ++ cs " (" ++ l ++ cs ")>")

/-! ### StreamHandler -/

/-- Lib/logging/__init__.py:1123-1132 -/
def streamInit : O × Option O → M U O Unit := fun (self, stream) => do
  let stream := stream.getD W.none
  do_ W "Handler.__init__(_)" [self]
  let stream ← if W.isNone stream = true then now W "sys.stderr" else pure stream
  W.setattr "stream" self stream
/-- Lib/logging/__init__.py:1134-1140 -/
def streamFlush : O → M U O Unit := fun self => do
  withX W (← W.attr "lock" self) fun _ => do
    if (← andM (do W.truth (← W.attr "stream" self)) (do W.test "hasattr(_, 'flush')" [← W.attr "stream" self])) = true then do_ W "_.flush()" [← W.attr "stream" self]
/-- Lib/logging/__init__.py:1142-1162 -/
def streamEmit : O × O → M U O Unit := fun (self, record) =>
  tryX (do
      let m ← W.call "_.format(_)" [self, record]
      let st ← W.attr "stream" self
      do_ W "_.write(_)" [st, ← W.call "_ + _" [m, ← W.attr "terminator" self]]
      do_ W "_.flush()" [self])
    (on2 W "RecursionError" (fun e => raise e) "Exception" fun _ => do_ W "_.handleError(_)" [self, record])
/-- Lib/logging/__init__.py:1164-1179 -/
def setStream : O × O → M U O O := fun (self, stream) => do
  if W.same stream (← W.attr "stream" self) = true then return W.none
  else
    let old ← W.attr "stream" self
    withX W (← W.attr "lock" self) fun _ => do do_ W "_.flush()" [self]; W.setattr "stream" self stream
    return old
/-- Lib/logging/__init__.py:1181-1188 -/
def streamRepr : O → M U O O := fun self => do
  let l ← levelText W self
  let n ← W.call "str(_)" [← W.call "getattr(_, 'name', '')" [← W.attr "stream" self]]
  let n ← if (← W.truth n) = true then W.call "_ += _" [n, W.s " "] else pure n
  let c ← W.text (← className W self)
  let n ← W.text n
  let l ← W.text l
  return W.str (cs "<" ++ c ++ cs " " ++ n ++ cs "(" ++ l ++ cs ")>")

/-! ### FileHandler -/

structure FileArgs (O : Type) where
  filename : O
  mode : Option O
  encoding : Option O
  delay : Option O
  errors : Option O
/-- Lib/logging/__init__.py:1197-1222 -/
def fileInit : O × FileArgs O → M U O Unit := fun (self, a) => do
  let f ← W.call "os.fspath(_)" [a.filename]
  let mode := a.mode.getD (W.s "a")
  let encoding := a.encoding.getD W.none
  let delay := a.delay.getD (W.bool false)
  W.setattr "baseFilename" self (← W.call "os.path.abspath(_)" [f])
  W.setattr "mode" self mode
  W.setattr "encoding" self encoding
  if (← W.test "_ in _" [W.s "b", mode]) = false then W.setattr "encoding" self (← W.call "io.text_encoding(_)" [encoding])
  W.setattr "errors" self (a.errors.getD W.none)
  W.setattr "delay" self delay
  W.setattr "_builtin_open" self (W.glob "open")
  if (← W.truth delay) = true then
    do_ W "Handler.__init__(_)" [self]
    W.setattr "stream" self W.none
  else do_ W "StreamHandler.__init__(_, _)" [self, ← W.call "_._open()" [self]]
/-- Lib/logging/__init__.py:1230-1237 -/
def dropStream (self : O) : M U O Unit := do
  if (← W.truth (← W.attr "stream" self)) = true then
    finallyX (do_ W "_.flush()" [self]) do
      let st ← W.attr "stream" self
      W.setattr "stream" self W.none
      if (← W.test "hasattr(_, 'close')" [st]) = true then do_ W "_.close()" [st]
/-- Lib/logging/__init__.py:1224-1243 -/
def fileClose : O → M U O Unit := fun self => do
  withX W (← W.attr "lock" self) fun _ => finallyX (dropStream W self) (do_ W "StreamHandler.close(_)" [self])
/-- Lib/logging/__init__.py:1245-1252 -/
def fileOpen : O → M U O O := fun self => do
  let f ← W.attr "_builtin_open" self
  let a ← W.attr "baseFilename" self
  let m ← W.attr "mode" self
  let e ← W.attr "encoding" self
  W.call "_(_, _, encoding=_, errors=_)" [f, a, m, e, ← W.attr "errors" self]
/-- Lib/logging/__init__.py:1254-1273 -/
def fileEmit : O × O → M U O Unit := fun (self, record) => do
  let go : M U O Unit := do if (← W.truth (← W.attr "stream" self)) = true then do_ W "StreamHandler.emit(_, _)" [self, record]
  if W.isNone (← W.attr "stream" self) = true then
    if (← orM (do W.test "_ != _" [← W.attr "mode" self, W.s "w"]) (do return !(← W.truth (← W.attr "_closed" self)))) = true then
      let opened ← tryX (do W.setattr "stream" self (← W.call "_._open()" [self]); return true) (on W "Exception" fun _ => do do_ W "_.handleError(_)" [self, record]; return false)
      if opened = true then go
    else go
  else go
/-- Lib/logging/__init__.py:1275-1277 -/
def fileRepr : O → M U O O := fun self => do
  let l ← levelText W self
  let c ← W.text (← className W self)
  let f ← W.text (← W.attr "baseFilename" self)
  let l ← W.text l
  return W.str (cs "<" ++ c ++ cs " " ++ f ++ cs " (" ++ l ++ cs ")>")
/-- Lib/logging/__init__.py:1286-1290 -/
def stderrInit : O × Option O → M U O Unit := fun (self, level) => do_ W "Handler.__init__(_, _)" [self, level.getD (W.int 0)]
/-- Lib/logging/__init__.py:1293-1294 -/
def stderrStream : O → M U O O := fun _ => now W "sys.stderr"

/-! ### shutdown and NullHandler -/

/-- Lib/logging/__init__.py:2269-2284 -/
def shutOne (h : O) : M U O Unit :=
  finallyX
    (tryX (do
        do_ W "_.acquire()" [h]
        if (← asks W "getattr(_, 'flushOnClose', True)" [h]) = true then do_ W "_.flush()" [h]
        do_ W "_.close()" [h])
      (onAny W ["OSError", "ValueError"] fun _ => return ()))
    (do_ W "_.release()" [h])
/-- Lib/logging/__init__.py:2256-2287 -/
def shutdown (n : Nat) : Option O → M U O Unit := fun l => do
  let l ← W.call "reversed(_)" [← W.call "_[:]" [l.getD (W.glob "_handlerList")]]
  over W n l () fun _ wr =>
    tryX (do
        let h ← W.call "_()" [wr]
        if (← W.truth h) = true then shutOne W h)
      (onAll fun e => do if (← nowIs W "raiseExceptions") = true then raise e)
/-- Lib/logging/__init__.py:2306-2307, 2309-2310 -/
def nullDo : O × O → M U O O := fun _ => return W.none
/-- Lib/logging/__init__.py:2312-2313 -/
def nullLock : O → M U O Unit := fun self => W.setattr "lock" self W.none
/-- Lib/logging/__init__.py:2315-2316 -/
def nullFork : O → M U O Unit := fun _ => return ()
end
end PyLean.TextLibs.Lg
