import PyLean.TextLibs.Lg.Base

/-! Lib/logging/__init__.py:1310-2005, CPython 3.15.2: the manager, loggers and adapters -/

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join oneOf over)
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- Lib/logging/__init__.py:1310-1314 -/
def placeInit : O × O → M U O Unit := fun (self, l) => do W.setattr "loggerMap" self (← W.call "{_: None}" [l])
/-- Lib/logging/__init__.py:1316-1321 -/
def placeAppend : O × O → M U O Unit := fun (self, l) => do
  if (← W.test "_ in _" [l, ← W.attr "loggerMap" self]) = false then do_ W "_[_] = _" [← W.attr "loggerMap" self, l, W.none]
/-- Lib/logging/__init__.py:1333-1336, 1405-1408 -/
def checkClass (klass : O) : M U O Unit := do
  if (← W.test "_ != _" [klass, W.glob "Logger"]) = true then
    if (← W.test "issubclass(_, Logger)" [klass]) = false then
      raise (W.exc "TypeError" [← W.call "_ + _" [W.s "logger not derived from logging.Logger: ", ← W.attr "__name__" klass]])
/-- Lib/logging/__init__.py:1327-1338 -/
def setLoggerClass : O → M U O Unit := fun klass => do checkClass W klass; do_ W "_loggerClass = _" [klass]

/-! ### Manager -/

/-- Lib/logging/__init__.py:1351-1360 -/
def managerInit : O × O → M U O Unit := fun (self, root) => do
  W.setattr "root" self root
  W.setattr "disable" self (W.int 0)
  W.setattr "emittedNoHandlerWarning" self (W.bool false)
  W.setattr "loggerDict" self (← W.call "{}" [])
  W.setattr "loggerClass" self W.none
  W.setattr "logRecordFactory" self W.none
/-- Lib/logging/__init__.py:1389-1391, 1395-1397: a new logger, in the dict under its name -/
def newLogger (self name : O) : M U O O := do
  let c ← orV W (← W.attr "loggerClass" self) (now W "_loggerClass")
  let l ← W.call "_(_)" [c, name]
  W.setattr "manager" l self
  do_ W "_[_] = _" [← W.attr "loggerDict" self, name, l]
  return l
/-- Lib/logging/__init__.py:1370-1399 -/
def getLogger_ : O × O → M U O O := fun (self, name) => do
  if (← W.test "isinstance(_, str)" [name]) = false then fail W "TypeError" (cs "A logger name must be a string") else
  locked W do
    if (← W.test "_ in _" [name, ← W.attr "loggerDict" self]) = true then
      let r ← W.call "_[_]" [← W.attr "loggerDict" self, name]
      if (← W.test "isinstance(_, PlaceHolder)" [r]) = true then
        let l ← newLogger W self name
        do_ W "_._fixupChildren(_, _)" [self, r, l]
        do_ W "_._fixupParents(_)" [self, l]
        return l
      else return r
    else
      let l ← newLogger W self name
      do_ W "_._fixupParents(_)" [self, l]
      return l
/-- Lib/logging/__init__.py:1366-1368: the setter of the property `disable`; the caches stay as they are. -/
def managerSetDisable : O × O → M U O Unit := fun (self, v) => putLevel W "_disable" self v
/-- Lib/logging/__init__.py:1401-1409 -/
def managerSetClass : O × O → M U O Unit := fun (self, klass) => do checkClass W klass; W.setattr "loggerClass" self klass
/-- Lib/logging/__init__.py:1427-1436: the name `sub` above the logger. The parent if it is one, else what there was. -/
def parentStep (self l rv sub : O) : M U O O := do
  if (← W.test "_ in _" [sub, ← W.attr "loggerDict" self]) = false then
    let p ← W.call "PlaceHolder(_)" [l]
    do_ W "_[_] = _" [← W.attr "loggerDict" self, sub, p]
    return rv
  else
    let x ← W.call "_[_]" [← W.attr "loggerDict" self, sub]
    if (← W.test "isinstance(_, Logger)" [x]) = true then return x
    else if (← W.test "isinstance(_, PlaceHolder)" [x]) = false then raise (W.exc "AssertionError" [])
    else do_ W "_.append(_)" [x, l]; return rv
/-- Lib/logging/__init__.py:1426-1437: `i` is where the dot is, `rv` the parent if it is found. -/
def parentLoop (n : Nat) (self l name : O) (i : Int) : M U O O := whileX W (fun (x : Int × O) => do
  if (← andM (return decide (0 < x.1)) (do return !(← W.truth x.2))) = true then
    let rv ← parentStep W self l x.2 (← W.call "_[:_]" [name, W.int x.1])
    return .inl (← W.num "_.rfind(_, _, _)" [name, W.s ".", W.int 0, W.int (x.1 - 1)], rv)
  else return .inr x.2) n (i, W.none)
/-- Lib/logging/__init__.py:1418-1440 -/
def fixupParents (n : Nat) : O × O → M U O Unit := fun (self, l) => do
  let name ← W.attr "name" l
  let rv ← parentLoop W n self l name (← W.num "_.rfind(_)" [name, W.s "."])
  let rv ← if (← W.truth rv) = false then W.attr "root" self else pure rv
  W.setattr "parent" l rv
/-- Lib/logging/__init__.py:1442-1453 -/
def fixupChildren (n : Nat) : O × O × O → M U O Unit := fun (_, ph, l) => do
  let name ← W.attr "name" l
  let k ← W.num "len(_)" [name]
  over W n (← W.call "_.keys()" [← W.attr "loggerMap" ph]) () fun _ c => do
    if (← W.test "_ != _" [← W.call "_[:_]" [← W.attr "name" (← W.attr "parent" c), W.int k], name]) = true then
      W.setattr "parent" l (← W.attr "parent" c)
      W.setattr "parent" c l
/-- Lib/logging/__init__.py:1455-1465 -/
def clearCache (n : Nat) : O → M U O Unit := fun self => locked W do
  over W n (← W.call "_.values()" [← W.attr "loggerDict" self]) () fun _ l => do
    if (← W.test "isinstance(_, Logger)" [l]) = true then do_ W "_.clear()" [← W.attr "_cache" l]
  do_ W "_.clear()" [← W.attr "_cache" (← W.attr "root" self)]

/-! ### Logger -/

/-- Lib/logging/__init__.py:1486-1497 -/
def loggerInit : O × O × Option O → M U O Unit := fun (self, name, level) => do
  do_ W "Filterer.__init__(_)" [self]
  W.setattr "name" self name
  putLevel W "level" self (level.getD (W.int 0))
  W.setattr "parent" self W.none
  W.setattr "propagate" self (W.bool true)
  W.setattr "handlers" self (← W.call "[]" [])
  W.setattr "disabled" self (W.bool false)
  W.setattr "_cache" self (← W.call "{}" [])
/-- Lib/logging/__init__.py:1499-1504 -/
def loggerSetLevel : O × O → M U O Unit := fun (self, level) => do
  putLevel W "level" self level
  do_ W "_._clear_cache()" [← W.attr "manager" self]
/-- `if self.isEnabledFor(L): self._log(L, msg, args, **kwargs)`: Lib/logging/__init__.py:1506-1516, 1518-1528, 1530-1540, 1547-1557, 1565-1575 -/
def logAt (l : Int) : O × O × O × O → M U O Unit := fun (self, msg, args, kw) => do
  if (← asks W "_.isEnabledFor(_)" [self, W.int l]) = true then do_ W "_._log(_, _, _, **_)" [self, W.int l, msg, args, kw]
/-- `warnings.warn("The 'warn' <what> is deprecated, use 'warning' instead", DeprecationWarning, 2)` -/
def oldWarn (what : String) : M U O Unit := do_ W "_.warn(_, _, _)" [W.glob "warnings", W.str (cs "The 'warn' " ++ cs what ++ cs " is deprecated, use 'warning' instead"), W.glob "DeprecationWarning", W.int 2]
/-- Lib/logging/__init__.py:1542-1545, 1928-1931 -/
def warn_ : O × O × O × O → M U O Unit := fun (self, msg, args, kw) => do oldWarn W "method"; do_ W "_.warning(_, *_, **_)" [self, msg, args, kw]
/-- Lib/logging/__init__.py:1559-1563 -/
def exception_ : O × O × O × O × Option O → M U O Unit := fun (self, msg, args, kw, e) => do_ W "_.error(_, *_, exc_info=_, **_)" [self, msg, args, e.getD (W.bool true), kw]
/-- Lib/logging/__init__.py:1577-1581 -/
def fatal_ : O × O × O × O → M U O Unit := fun (self, msg, args, kw) => do_ W "_.critical(_, *_, **_)" [self, msg, args, kw]
/-- Lib/logging/__init__.py:1583-1598 -/
def log_ : O × O × O × O × O → M U O Unit := fun (self, level, msg, args, kw) => do
  if (← W.test "isinstance(_, int)" [level]) = false then
    if (← nowIs W "raiseExceptions") = true then fail W "TypeError" (cs "level must be an integer")
  else if (← asks W "_.isEnabledFor(_)" [self, level]) = true then do_ W "_._log(_, _, _, **_)" [self, level, msg, args, kw]
/-- Lib/logging/__init__.py:1610-1622: `level` frames that are not internal up from `f`, or as far as the frames go. It is an int. -/
def callerFrame (n : Nat) (f : O) (level : Int) : M U O O := whileX W (fun (x : O × Int) => do
  if 0 < x.2 then
    let g ← W.attr "f_back" x.1
    if W.isNone g = true then return .inr x.1
    else if (← asks W "_is_internal_frame(_)" [g]) = false then return .inl (g, x.2 - 1) else return .inl (g, x.2)
  else return .inr x.1) n (f, level)
/-- Lib/logging/__init__.py:1626-1631 -/
def stackText (f : O) : M U O O := do
  withX W (← W.call "io.StringIO()" []) fun sio => do
    do_ W "_.write(_)" [sio, W.s "Stack (most recent call last):\n"]
    do_ W "traceback.print_stack(_, file=_)" [f, sio]
    let t ← W.call "_.getvalue()" [sio]
    if (← W.test "_ == _" [← W.call "_[_]" [t, W.int (-1)], W.s "\n"]) = true then W.call "_[:_]" [t, W.int (-1)] else return t
/-- Lib/logging/__init__.py:1600-1632, with an int for `stacklevel` -/
def findCaller (n : Nat) : O × Option O × Option Int → M U O O := fun (_, si, level) => do
  let f ← W.call "currentframe()" []
  if W.isNone f = true then return W.tup [W.s "(unknown file)", W.int 0, W.s "(unknown function)", W.none] else
  let f ← callerFrame W n f (level.getD 1)
  let co ← W.attr "f_code" f
  let t ← if (← W.truth (si.getD (W.bool false))) = true then stackText W f else pure W.none
  let a ← W.attr "co_filename" co
  let b ← W.attr "f_lineno" f
  return W.tup [a, b, ← W.attr "co_name" co, t]
structure MakeArgs (O : Type) where
  name : O
  level : O
  fn : O
  lno : O
  msg : O
  args : O
  excInfo : O
  func : Option O
  extra : Option O
  sinfo : Option O
/-- Lib/logging/__init__.py:1634-1647 -/
def makeRecord (n : Nat) : O × MakeArgs O → M U O O := fun (_, a) => do
  let r ← W.call "_(_, _, _, _, _, _, _, _, _)" [← now W "_logRecordFactory", a.name, a.level, a.fn, a.lno, a.msg, a.args, a.excInfo, a.func.getD W.none, a.sinfo.getD W.none]
  let extra := a.extra.getD W.none
  if W.isNone extra = false then
    over W n extra () fun _ key => do
      if (← orM (oneOf W key ["message", "asctime"]) (do W.test "_ in _" [key, ← W.attr "__dict__" r])) = true then failF W "KeyError" "Attempt to overwrite %r in LogRecord" key
      else
        let v ← W.call "_[_]" [extra, key]
        do_ W "_[_] = _" [← W.attr "__dict__" r, key, v]
  return r
structure LogArgs (O : Type) where
  level : O
  msg : O
  args : O
  excInfo : Option O
  extra : Option O
  stackInfo : Option O
  stacklevel : Option O
/-- Lib/logging/__init__.py:1655-1665: file, line, function and stack text. Another number of items than four is a ValueError of the unpacking at :1661, which the clause at :1662 takes too. -/
def callerOf (self si level : O) : M U O (O × O × O × O) := do
  let no : O × O × O × O := (W.s "(unknown file)", W.int 0, W.s "(unknown function)", W.none)
  if (← nowIs W "_srcfile") = true then
    tryX (do
        match ← W.items (← W.call "_.findCaller(_, _)" [self, si, level]) with
        | [a, b, c, d] => return (a, b, c, d)
        | _ => return no) (on W "ValueError" fun _ => return no)
  else return no
/-- Lib/logging/__init__.py:1666-1670 -/
def excTuple (e : O) : M U O O := do
  if (← W.truth e) = true then
    if (← W.test "isinstance(_, BaseException)" [e]) = true then
      let t ← W.call "type(_)" [e]
      return W.tup [t, e, ← W.attr "__traceback__" e]
    else if (← W.test "isinstance(_, tuple)" [e]) = false then W.call "sys.exc_info()" [] else return e
  else return e
/-- Lib/logging/__init__.py:1649-1673 -/
def logLow : O × LogArgs O → M U O Unit := fun (self, a) => do
  let (fn, lno, func, sinfo) ← callerOf W self (a.stackInfo.getD (W.bool false)) (a.stacklevel.getD (W.int 1))
  let e ← excTuple W (a.excInfo.getD W.none)
  let r ← W.call "_.makeRecord(_, _, _, _, _, _, _, _, _, _)" [self, ← W.attr "name" self, a.level, fn, lno, a.msg, a.args, e, func, a.extra.getD W.none, sinfo]
  do_ W "_.handle(_)" [self, r]
/-- Lib/logging/__init__.py:1675-1689 -/
def loggerHandle : O × O → M U O Unit := fun (self, record) => do
  if (← W.truth (← W.attr "disabled" self)) = false then
    let m ← W.call "_.filter(_)" [self, record]
    if (← W.truth m) = true then
      let record ← if (← W.test "isinstance(_, LogRecord)" [m]) = true then pure m else pure record
      do_ W "_.callHandlers(_)" [self, record]
/-- Lib/logging/__init__.py:1691-1697 -/
def addHandler : O × O → M U O Unit := fun (self, x) => locked W do
  if (← W.test "_ in _" [x, ← W.attr "handlers" self]) = false then do_ W "_.append(_)" [← W.attr "handlers" self, x]
/-- Lib/logging/__init__.py:1699-1709 -/
def removeHandler : O × O → M U O Unit := fun (self, x) => locked W do
  if (← W.test "_ in _" [x, ← W.attr "handlers" self]) = true then
    let l ← W.call "_.copy()" [← W.attr "handlers" self]
    do_ W "_.remove(_)" [l, x]
    W.setattr "handlers" self l
/-- Lib/logging/__init__.py:1711-1731 -/
def hasHandlers (n : Nat) : O → M U O O := fun self => whileX W (fun c => do
  if (← W.truth c) = false then return .inr (W.bool false)
  else if (← W.truth (← W.attr "handlers" c)) = true then return .inr (W.bool true)
  else if (← W.truth (← W.attr "propagate" c)) = false then return .inr (W.bool false)
  else return .inl (← W.attr "parent" c)) n self
/-- Lib/logging/__init__.py:1746-1749: the handlers of one logger; how many there were -/
def ownHandlers (n : Nat) (record c : O) (found : Int) : M U O Int := do
  over W n (← W.attr "handlers" c) found fun found x => do
    let l ← W.attr "levelno" record
    if (← W.test "_ >= _" [l, ← W.attr "level" x]) = true then do_ W "_.handle(_)" [x, record]
    return found + 1
/-- Lib/logging/__init__.py:1743-1753 -/
def upHandlers (n : Nat) (self record : O) : M U O Int := whileX W (fun (x : O × Int) => do
  if (← W.truth x.1) = false then return .inr x.2
  else
    let found ← ownHandlers W n record x.1 x.2
    if (← W.truth (← W.attr "propagate" x.1)) = false then return .inr found else return .inl (← W.attr "parent" x.1, found)) n (self, 0)
/-- Lib/logging/__init__.py:1755-1761 -/
def noHandlers (self record : O) : M U O Unit := do
  if (← nowIs W "lastResort") = true then
    let l ← W.attr "levelno" record
    if (← W.test "_ >= _" [l, ← W.attr "level" (← now W "lastResort")]) = true then do_ W "_.handle(_)" [← now W "lastResort", record]
  else if (← andM (nowIs W "raiseExceptions") (do return !(← W.truth (← W.attr "emittedNoHandlerWarning" (← W.attr "manager" self))))) = true then
    let e ← now W "sys.stderr"
    do_ W "_.write(_)" [e, ← fmt W "No handlers could be found for logger \"%s\"\n" (← W.attr "name" self)]
    W.setattr "emittedNoHandlerWarning" (← W.attr "manager" self) (W.bool true)
/-- Lib/logging/__init__.py:1733-1761 -/
def callHandlers (n : Nat) : O × O → M U O Unit := fun (self, record) => do
  if (← upHandlers W n self record) = 0 then noHandlers W self record
/-- Lib/logging/__init__.py:1763-1775 -/
def effectiveLevel (n : Nat) : O → M U O O := fun self => whileX W (fun l => do
  if (← W.truth l) = false then return .inr (W.int 0)
  else if (← W.truth (← W.attr "level" l)) = true then return .inr (← W.attr "level" l)
  else return .inl (← W.attr "parent" l)) n self
/-- Lib/logging/__init__.py:1777-1794. A value is put into the cache that `self._cache` is after it is known. -/
def isEnabledFor : O × O → M U O O := fun (self, level) => do
  if (← W.truth (← W.attr "disabled" self)) = true then return W.bool false else
  tryX (do W.call "_[_]" [← W.attr "_cache" self, level]) (on W "KeyError" fun _ => locked W do
    if (← asks W "_ >= _" [← W.attr "disable" (← W.attr "manager" self), level]) = true then
      do_ W "_[_] = _" [← W.attr "_cache" self, level, W.bool false]
      return W.bool false
    else
      let b ← W.call "_ >= _" [level, ← W.call "_.getEffectiveLevel()" [self]]
      do_ W "_[_] = _" [← W.attr "_cache" self, level, b]
      return b)
/-- Lib/logging/__init__.py:1796-1813 -/
def getChild : O × O → M U O O := fun (self, suffix) => do
  let suffix ← if W.same (← W.attr "root" self) self = false then join W "." (W.tup [← W.attr "name" self, suffix]) else pure suffix
  W.call "_.getLogger(_)" [← W.attr "manager" self, suffix]
/-- Lib/logging/__init__.py:1817-1820 -/
def hierLevel (l : O) : M U O Int := do
  if W.same l (← W.attr "root" (← W.attr "manager" l)) = true then return 0
  else return 1 + (← W.num "_.count(_)" [← W.attr "name" l, W.s "."])
/-- Lib/logging/__init__.py:1828-1829 -/
def isChild (self item : O) : M U O Bool :=
  andM (W.test "isinstance(_, Logger)" [item]) (andM (do return W.same (← W.attr "parent" item) self) (do
    let a ← hierLevel W item
    return a == 1 + (← hierLevel W (← W.attr "parent" item))))
/-- Lib/logging/__init__.py:1815-1829. The set is made of the items in the order of the dict. -/
def getChildren (n : Nat) : O → M U O O := fun self => do
  let d ← W.attr "loggerDict" (← W.attr "manager" self)
  locked W do
    let l ← over W n (← W.call "_.values()" [d]) [] fun r x => do if (← isChild W self x) = true then return r ++ [x] else return r
    W.call "set(_)" [W.lst l]
/-- Lib/logging/__init__.py:1831-1833 -/
def loggerRepr : O → M U O O := fun self => do
  let l ← W.call "getLevelName(_)" [← W.call "_.getEffectiveLevel()" [self]]
  let c ← W.text (← className W self)
  let n ← W.text (← W.attr "name" self)
  let l ← W.text l
  return W.str (cs "<" ++ c ++ cs " " ++ n ++ cs " (" ++ l ++ cs ")>")
/-- Lib/logging/__init__.py:1835-1839 -/
def loggerReduce : O → M U O O := fun self => do
  if W.same (← W.call "getLogger(_)" [← W.attr "name" self]) self = false then
    do_ W "import pickle" []
    raise (W.exc "pickle.PicklingError" [W.s "logger cannot be pickled"])
  else return W.tup [W.glob "getLogger", W.tup [← W.attr "name" self]]
/-- Lib/logging/__init__.py:1848-1852 -/
def rootInit : O × O → M U O Unit := fun (self, level) => do_ W "Logger.__init__(_, _, _)" [self, W.s "root", level]
/-- Lib/logging/__init__.py:1854-1855 -/
def rootReduce : O → M U O O := fun _ => return W.tup [W.glob "getLogger", W.tup []]

/-! ### LoggerAdapter -/

/-- Lib/logging/__init__.py:1865-1888 -/
def adapterInit : O × O × Option O × Option O → M U O Unit := fun (self, logger, extra, merge) => do
  W.setattr "logger" self logger
  W.setattr "extra" self (extra.getD W.none)
  W.setattr "merge_extra" self (merge.getD (W.bool false))
/-- Lib/logging/__init__.py:1890-1905 -/
def adapterProcess : O × O × O → M U O O := fun (self, msg, kw) => do
  if (← andM (do W.truth (← W.attr "merge_extra" self)) (do return !(W.isNone (← W.call "_.get(_)" [kw, W.s "extra"])))) = true then
    if W.isNone (← W.attr "extra" self) = false then
      let a ← W.attr "extra" self
      do_ W "_[_] = _" [kw, W.s "extra", ← W.call "{**_, **_}" [a, ← W.call "_[_]" [kw, W.s "extra"]]]
  else do_ W "_[_] = _" [kw, W.s "extra", ← W.attr "extra" self]
  return W.tup [msg, kw]
/-- `self.log(L, msg, *args, **kwargs)`: Lib/logging/__init__.py:1910-1914, 1916-1920, 1922-1926, 1933-1937, 1945-1949 -/
def adaptAt (l : Int) : O × O × O × O → M U O Unit := fun (self, msg, args, kw) => do_ W "_.log(_, _, *_, **_)" [self, W.int l, msg, args, kw]
/-- Lib/logging/__init__.py:1939-1943 -/
def adaptException : O × O × O × O × Option O → M U O Unit := fun (self, msg, args, kw, e) => do_ W "_.log(_, _, *_, exc_info=_, **_)" [self, W.int 40, msg, args, e.getD (W.bool true), kw]
/-- Lib/logging/__init__.py:1951-1958 -/
def adaptLog : O × O × O × O × O → M U O Unit := fun (self, level, msg, args, kw) => do
  if (← asks W "_.isEnabledFor(_)" [self, level]) = true then
    let (msg, kw) ← W.pair (← W.call "_.process(_, _)" [self, msg, kw])
    do_ W "_.log(_, _, *_, **_)" [← W.attr "logger" self, level, msg, args, kw]
/-- `return self.logger.n(...)`: Lib/logging/__init__.py:1960-1964, 1972-1976, 1978-1982 -/
def viaLogger (n : String) : O × List O → M U O O := fun (self, a) => do W.call n ((← W.attr "logger" self) :: a)
/-- Lib/logging/__init__.py:1966-1970: the value of the call is not given on. -/
def adaptSetLevel : O × O → M U O Unit := fun (self, level) => do do_ W "_.setLevel(_)" [← W.attr "logger" self, level]
/-- Lib/logging/__init__.py:1984-1988 -/
def adaptLow : O × O × O × O × O → M U O O := fun (self, level, msg, args, kw) => do W.call "_._log(_, _, _, **_)" [← W.attr "logger" self, level, msg, args, kw]
/-- `return self.logger.n`: Lib/logging/__init__.py:1991-1992, 1999-2000 -/
def loggerAttr (n : String) : O → M U O O := fun self => do W.attr n (← W.attr "logger" self)
/-- Lib/logging/__init__.py:1995-1996 -/
def adaptSetManager : O × O → M U O Unit := fun (self, v) => do W.setattr "manager" (← W.attr "logger" self) v
/-- Lib/logging/__init__.py:2002-2005 -/
def adapterRepr : O → M U O O := fun self => do
  let g ← W.attr "logger" self
  let l ← W.call "getLevelName(_)" [← W.call "_.getEffectiveLevel()" [g]]
  let c ← W.text (← className W self)
  let n ← W.text (← W.attr "name" g)
  let l ← W.text l
  return W.str (cs "<" ++ c ++ cs " " ++ n ++ cs " (" ++ l ++ cs ")>")
end
end PyLean.TextLibs.Lg
