import PyLean.TextLibs.Lg.Base

/-! Lib/logging/__init__.py:123-772, CPython 3.15.2: level names, the locks around a fork, records, styles and formatters -/

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join oneOf over)
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- Lib/logging/__init__.py:123-124 -/
def levelNamesMapping : Unit → M U O O := fun _ => W.call "_.copy()" [W.glob "_nameToLevel"]
/-- Lib/logging/__init__.py:126-151 -/
def getLevelName : O → M U O O := fun level => do
  let r ← W.call "_.get(_)" [W.glob "_levelToName", level]
  if W.isNone r = false then return r else
  let r ← W.call "_.get(_)" [W.glob "_nameToLevel", level]
  if W.isNone r = false then return r else fmt W "Level %s" level
/-- Lib/logging/__init__.py:153-161 -/
def addLevelName : O × O → M U O Unit := fun (level, name) => locked W do
  do_ W "_[_] = _" [W.glob "_levelToName", level, name]
  do_ W "_[_] = _" [W.glob "_nameToLevel", name, level]
/-- Lib/logging/__init__.py:166-171. The exception is made and caught here, so the frame of its traceback is that of this call. -/
def currentframe : Unit → M U O O := fun _ => do
  let t ← W.attr "__traceback__" (W.exc "Exception" [])
  W.attr "f_back" (← W.attr "tb_frame" t)
/-- Lib/logging/__init__.py:194-199 -/
def isInternal : O → M U O O := fun frame => do
  let f ← W.call "os.path.normcase(_)" [← W.attr "co_filename" (← W.attr "f_code" frame)]
  let b ← W.call "_ == _" [f, ← now W "_srcfile"]
  if (← W.truth b) = true then return b
  else if (← W.test "_ in _" [W.s "importlib", f]) = true then return W.bool (← W.test "_ in _" [W.s "_bootstrap", f])
  else return W.bool false
/-- Lib/logging/__init__.py:202-212 -/
def checkLevel : O → M U O O := fun level => do
  if (← W.test "isinstance(_, int)" [level]) = true then return level
  else if (← W.test "_ == _" [← W.call "str(_)" [level], level]) = true then
    if (← W.test "_ in _" [level, W.glob "_nameToLevel"]) = false then failF W "ValueError" "Unknown level: %r" level
    else W.call "_[_]" [W.glob "_nameToLevel", level]
  else fail W "TypeError" (cs "Level not an integer or a valid string: " ++ (← W.repr level))
/-- Lib/logging/__init__.py:228-240 -/
def prepareFork : Unit → M U O Unit := fun _ =>
  tryX (do_ W "_.acquire()" [W.glob "_lock"]) (onAll fun e => do do_ W "_.release()" [W.glob "_lock"]; raise e)
/-- Lib/logging/__init__.py:242-248 -/
def afterFork : Unit → M U O Unit := fun _ => do_ W "_.release()" [W.glob "_lock"]
/-- Lib/logging/__init__.py:254-255, for a system without `os.register_at_fork` -/
def noFork : O → M U O Unit := fun _ => return ()
/-- Lib/logging/__init__.py:262-264 -/
def registerFork : O → M U O Unit := fun x => locked W do do_ W "_.add(_)" [W.glob "_at_fork_reinit_lock_weakset", x]
/-- Lib/logging/__init__.py:266-272 -/
def childFork (n : Nat) : Unit → M U O Unit := fun _ => do
  over W n (W.glob "_at_fork_reinit_lock_weakset") () fun _ x => do_ W "_._at_fork_reinit()" [x]
  do_ W "_._at_fork_reinit()" [W.glob "_lock"]

/-! ### Records -/

structure RecArgs (O : Type) where
  name : O
  level : O
  pathname : O
  lineno : O
  msg : O
  args : O
  excInfo : O
  func : Option O
  sinfo : Option O
/-- Lib/logging/__init__.py:321-323 -/
def oneMap (args : O) : M U O O := do
  let c ← andM (W.truth args) (andM (do return (← W.num "len(_)" [args]) == 1) (andM (do W.test "isinstance(_, collections.abc.Mapping)" [← W.call "_[_]" [args, W.int 0]]) (asks W "_[_]" [args, W.int 0])))
  if c = true then W.call "_[_]" [args, W.int 0] else return args
/-- Lib/logging/__init__.py:328-333 -/
def recFile (self pathname : O) : M U O Unit :=
  tryX (do W.setattr "filename" self (← W.call "os.path.basename(_)" [pathname])
           W.setattr "module" self (← W.call "_[_]" [← W.call "os.path.splitext(_)" [← W.attr "filename" self], W.int 0]))
    (onAny W ["TypeError", "ValueError", "AttributeError"] fun _ => do W.setattr "filename" self pathname; W.setattr "module" self (W.s "Unknown module"))
/-- Lib/logging/__init__.py:339-349. `ct` is the time in nanoseconds. -/
def recTime (self ct : O) : M U O Unit := do
  W.setattr "created" self (← W.call "_ / _" [ct, W.glob "1e9"])
  let ms ← W.call "_ // _" [← W.call "_ % _" [ct, W.int 1000000000], W.int 1000000]
  W.setattr "msecs" self (← W.call "_ + _" [ms, W.glob "0.0"])
  let c ← andM (do W.test "_ == _" [← W.attr "msecs" self, W.glob "999.0"]) (do
    let i ← W.call "int(_)" [← W.attr "created" self]
    W.test "_ != _" [i, ← W.call "_ // _" [ct, W.int 1000000000]])
  if c = true then W.setattr "msecs" self (W.glob "0.0")
  W.setattr "relativeCreated" self (← W.call "_ / _" [← W.call "_ - _" [ct, W.glob "_startTime"], W.glob "1e6"])
/-- Lib/logging/__init__.py:350-355 -/
def recThread (self : O) : M U O Unit := do
  if (← nowIs W "logThreads") = true then
    W.setattr "thread" self (← W.call "threading.get_ident()" [])
    W.setattr "threadName" self (← W.attr "name" (← W.call "threading.current_thread()" []))
  else
    W.setattr "thread" self W.none
    W.setattr "threadName" self W.none
/-- Lib/logging/__init__.py:356-373 -/
def recProcess (self : O) : M U O Unit := do
  if (← nowIs W "logMultiprocessing") = false then W.setattr "processName" self W.none
  else
    W.setattr "processName" self (W.s "MainProcess")
    let mp ← W.call "sys.modules.get(_)" [W.s "multiprocessing"]
    if W.isNone mp = false then
      tryX (do W.setattr "processName" self (← W.attr "name" (← W.call "_.current_process()" [mp]))) (on W "Exception" fun _ => return ())
  if (← andM (nowIs W "logProcesses") (W.test "hasattr(os, 'getpid')" [])) = true then W.setattr "process" self (← W.call "os.getpid()" [])
  else W.setattr "process" self W.none
/-- Lib/logging/__init__.py:375-382 -/
def recTask (self : O) : M U O Unit := do
  W.setattr "taskName" self W.none
  if (← nowIs W "logAsyncioTasks") = true then
    let a ← W.call "sys.modules.get(_)" [W.s "asyncio"]
    if (← W.truth a) = true then
      tryX (do W.setattr "taskName" self (← W.call "_.get_name()" [← W.call "_.current_task()" [a]])) (on W "Exception" fun _ => return ())
/-- Lib/logging/__init__.py:295-382. Other keyword arguments are taken and not looked at. -/
def recordInit : O × RecArgs O → M U O Unit := fun (self, a) => do
  let ct ← W.call "time.time_ns()" []
  W.setattr "name" self a.name
  W.setattr "msg" self a.msg
  W.setattr "args" self (← oneMap W a.args)
  W.setattr "levelname" self (← W.call "getLevelName(_)" [a.level])
  W.setattr "levelno" self a.level
  W.setattr "pathname" self a.pathname
  recFile W self a.pathname
  W.setattr "exc_info" self a.excInfo
  W.setattr "exc_text" self W.none
  W.setattr "stack_info" self (a.sinfo.getD W.none)
  W.setattr "lineno" self a.lineno
  W.setattr "funcName" self (a.func.getD W.none)
  recTime W self ct
  recThread W self
  recProcess W self
  recTask W self
/-- Lib/logging/__init__.py:384-386 -/
def recordRepr : O → M U O O := fun self => do
  let a ← W.text (← W.attr "name" self)
  let b ← W.text (← W.attr "levelno" self)
  let c ← W.text (← W.attr "pathname" self)
  let d ← W.text (← W.attr "lineno" self)
  let e ← W.text (← W.attr "msg" self)
  return W.str (cs "<LogRecord: " ++ a ++ cs ", " ++ b ++ cs ", " ++ c ++ cs ", " ++ d ++ cs ", \"" ++ e ++ cs "\">")
/-- Lib/logging/__init__.py:388-398 -/
def getMessage : O → M U O O := fun self => do
  let m ← W.call "str(_)" [← W.attr "msg" self]
  if (← W.truth (← W.attr "args" self)) = true then W.call "_ % _" [m, ← W.attr "args" self] else return m
/-- `global n; n = x`: Lib/logging/__init__.py:405-413 for `_logRecordFactory` -/
def setGlobal (n : String) : O → M U O Unit := fun x => do_ W n [x]
/-- `return n`: Lib/logging/__init__.py:415-420 for `_logRecordFactory`, 1340-1344 for `_loggerClass` -/
def getGlobal (n : String) : Unit → M U O O := fun _ => now W n
/-- Lib/logging/__init__.py:422-431 -/
def makeLogRecord : O → M U O O := fun d => do
  let r ← W.call "_(_, _, _, _, _, _, _, _)" [← now W "_logRecordFactory", W.none, W.none, W.s "", W.int 0, W.s "", W.tup [], W.none, W.none]
  do_ W "_.update(_)" [← W.attr "__dict__" r, d]
  return r

/-! ### Styles -/

/-- Lib/logging/__init__.py:448-450 -/
def percentInit : O × O × Option O → M U O Unit := fun (self, f, d) => do
  W.setattr "_fmt" self (← orV W f (W.attr "default_format" self))
  W.setattr "_defaults" self (d.getD W.none)
/-- Lib/logging/__init__.py:452-453 -/
def percentTime : O → M U O O := fun self => do
  let f ← W.attr "_fmt" self
  return W.bool (0 ≤ (← W.num "_.find(_)" [f, ← W.attr "asctime_search" self]))
/-- Lib/logging/__init__.py:455-458 -/
def percentValidate : O → M U O Unit := fun self => do
  let p ← W.attr "validation_pattern" self
  if (← asks W "_.search(_)" [p, ← W.attr "_fmt" self]) = false then
    let f ← W.text (← W.attr "_fmt" self)
    let c ← W.text (← W.call "_[_]" [← W.attr "default_format" self, W.int 0])
    fail W "ValueError" (cs "Invalid format '" ++ f ++ cs "' for '" ++ c ++ cs "' style")
/-- Lib/logging/__init__.py:461-464, 483-486, 536-539: the defaults, if they are true, under the attributes of the record -/
def styleValues (self record : O) : M U O O := do
  let d ← W.attr "_defaults" self
  if (← W.truth d) = true then W.call "_ | _" [d, ← W.attr "__dict__" record] else W.attr "__dict__" record
/-- Lib/logging/__init__.py:460-465 -/
def percentFormat_ : O × O → M U O O := fun (self, record) => do
  let v ← styleValues W self record
  W.call "_ % _" [← W.attr "_fmt" self, v]
/-- Lib/logging/__init__.py:467-471 -/
def percentFormat : O × O → M U O O := fun (self, record) =>
  tryX (W.call "_._format(_)" [self, record]) (on W "KeyError" fun e => failF W "ValueError" "Formatting field not found in record: %s" e)
/-- Lib/logging/__init__.py:482-487 -/
def braceFormat_ : O × O → M U O O := fun (self, record) => do
  let v ← styleValues W self record
  W.call "_.format(**_)" [← W.attr "_fmt" self, v]
/-- Lib/logging/__init__.py:493-501, one replacement field; `b`: a field with a name was seen -/
def bracePart (self : O) (b : Bool) (x : O) : M U O Bool := do
  match ← W.items x with
  | [_, name, spec, conv] =>
    let b ← if (← W.truth name) = true then do
        if (← asks W "_.match(_)" [← W.attr "field_spec" self, name]) = false then failF W "ValueError" "invalid field name/expression: %r" name else pure true
      else pure b
    if (← andM (W.truth conv) (do return !(← W.test "_ in _" [conv, W.s "rsa"]))) = true then failF W "ValueError" "invalid conversion: %r" conv else
    if (← andM (W.truth spec) (do return !(← asks W "_.match(_)" [← W.attr "fmt_spec" self, spec]))) = true then failF W "ValueError" "bad specifier: %r" spec else return b
  | _ => raise W.out
/-- Lib/logging/__init__.py:489-505. Of the set of the names only this is used, whether it is empty. -/
def braceValidate (n : Nat) : O → M U O Unit := fun self => do
  let b ← tryX (do over W n (← W.call "_.parse(_)" [W.glob "_str_formatter", ← W.attr "_fmt" self]) false (bracePart W self))
    (on W "ValueError" fun e => failF W "ValueError" "invalid format: %s" e)
  if b = false then fail W "ValueError" (cs "invalid format: no fields")
/-- Lib/logging/__init__.py:513-515 -/
def dollarInit : O × O × O → M U O Unit := fun (self, args, kw) => do
  do_ W "super().__init__(*_, **_)" [args, kw]
  W.setattr "_tpl" self (← W.call "Template(_)" [← W.attr "_fmt" self])
/-- Lib/logging/__init__.py:517-519 -/
def dollarTime : O → M U O O := fun self => do
  let f ← W.attr "_fmt" self
  if 0 ≤ (← W.num "_.find(_)" [f, W.s "$asctime"]) then return W.bool true
  else return W.bool (0 ≤ (← W.num "_.find(_)" [f, ← W.attr "asctime_search" self]))
/-- Lib/logging/__init__.py:525-531, one match -/
def dollarPart (b : Bool) (m : O) : M U O Bool := do
  let d ← W.call "_.groupdict()" [m]
  if (← asks W "_[_]" [d, W.s "named"]) = true then do_ W "_[_]" [d, W.s "named"]; return true
  else if (← asks W "_[_]" [d, W.s "braced"]) = true then do_ W "_[_]" [d, W.s "braced"]; return true
  else if (← W.test "_ == _" [← W.call "_.group(_)" [m, W.int 0], W.s "$"]) = true then fail W "ValueError" (cs "invalid format: bare '$' not allowed")
  else return b
/-- Lib/logging/__init__.py:521-533 -/
def dollarValidate (n : Nat) : O → M U O Unit := fun self => do
  let p ← now W "Template.pattern"
  let b ← over W n (← W.call "_.finditer(_)" [p, ← W.attr "_fmt" self]) false (dollarPart W)
  if b = false then fail W "ValueError" (cs "invalid format: no fields")
/-- Lib/logging/__init__.py:535-540 -/
def dollarFormat_ : O × O → M U O O := fun (self, record) => do
  let v ← styleValues W self record
  W.call "_.substitute(**_)" [← W.attr "_tpl" self, v]

/-! ### Formatters -/

/-- `raise ValueError('Style must be one of: %s' % ','.join(_STYLES.keys()))` -/
def badStyle {α : Type} : M U O α := do failF W "ValueError" "Style must be one of: %s" (← join W "," (← W.call "_.keys()" [W.glob "_STYLES"]))
structure FmtArgs (O : Type) where
  fmt : Option O
  datefmt : Option O
  style : Option O
  validate : Option O
  defaults : Option O
/-- Lib/logging/__init__.py:598-623 -/
def formatterInit : O × FmtArgs O → M U O Unit := fun (self, a) => do
  let style := a.style.getD (W.s "%")
  if (← W.test "_ in _" [style, W.glob "_STYLES"]) = false then badStyle W else
  let c ← W.call "_[_]" [← W.call "_[_]" [W.glob "_STYLES", style], W.int 0]
  W.setattr "_style" self (← W.call "_(_, defaults=_)" [c, a.fmt.getD W.none, a.defaults.getD W.none])
  if (← W.truth (a.validate.getD (W.bool true))) = true then do_ W "_.validate()" [← W.attr "_style" self]
  W.setattr "_fmt" self (← W.attr "_fmt" (← W.attr "_style" self))
  W.setattr "datefmt" self (a.datefmt.getD W.none)
/-- `'<%s (%s)>' % (self.__class__.__name__, self.n)`: Lib/logging/__init__.py:625-626 for `_fmt`, 800-801 for `name` -/
def reprOf (n : String) : O → M U O O := fun self => do
  let c ← W.text (← className W self)
  let f ← W.text (← W.attr n self)
  return W.str (cs "<" ++ c ++ cs " (" ++ f ++ cs ")>")
/-- Lib/logging/__init__.py:631-656 -/
def formatTime : O × O × Option O → M U O O := fun (self, record, datefmt) => do
  let datefmt := datefmt.getD W.none
  let ct ← W.call "_.converter(_)" [self, ← W.attr "created" record]
  if (← W.truth datefmt) = true then W.call "time.strftime(_, _)" [datefmt, ct]
  else
    let s ← W.call "time.strftime(_, _)" [← W.attr "default_time_format" self, ct]
    if (← W.truth (← W.attr "default_msec_format" self)) = true then
      let f ← W.attr "default_msec_format" self
      W.call "_ % _" [f, W.tup [s, ← W.attr "msecs" record]]
    else return s
/-- Lib/logging/__init__.py:658-675 -/
def formatException : O × O → M U O O := fun (_, ei) => do
  let sio ← W.call "io.StringIO()" []
  let tb ← W.call "_[_]" [ei, W.int 2]
  let t ← W.call "_[_]" [ei, W.int 0]
  do_ W "traceback.print_exception(_, _, _, limit=_, file=_)" [t, ← W.call "_[_]" [ei, W.int 1], tb, W.none, sio]
  let s ← W.call "_.getvalue()" [sio]
  do_ W "_.close()" [sio]
  if (← W.test "_ == _" [← W.call "_[_:]" [s, W.int (-1)], W.s "\n"]) = true then W.call "_[:_]" [s, W.int (-1)] else return s
/-- Lib/logging/__init__.py:677-681 -/
def usesTime : O → M U O O := fun self => do W.call "_.usesTime()" [← W.attr "_style" self]
/-- Lib/logging/__init__.py:683-684 -/
def formatMessage : O × O → M U O O := fun (self, record) => do W.call "_.format(_)" [← W.attr "_style" self, record]
/-- Lib/logging/__init__.py:686-697 -/
def formatStack : O × O → M U O O := fun (_, x) => return x
/-- `if s[-1:] != "\n": s = s + "\n"` -/
def endLine (s : O) : M U O O := do if (← W.test "_ != _" [← W.call "_[_:]" [s, W.int (-1)], W.s "\n"]) = true then W.call "_ + _" [s, W.s "\n"] else return s
/-- Lib/logging/__init__.py:699-729 -/
def format : O × O → M U O O := fun (self, record) => do
  W.setattr "message" record (← W.call "_.getMessage()" [record])
  if (← asks W "_.usesTime()" [self]) = true then W.setattr "asctime" record (← W.call "_.formatTime(_, _)" [self, record, ← W.attr "datefmt" self])
  let s ← W.call "_.formatMessage(_)" [self, record]
  if (← W.truth (← W.attr "exc_info" record)) = true then
    if (← W.truth (← W.attr "exc_text" record)) = false then W.setattr "exc_text" record (← W.call "_.formatException(_)" [self, ← W.attr "exc_info" record])
  let s ← if (← W.truth (← W.attr "exc_text" record)) = true then do
      let s ← endLine W s
      W.call "_ + _" [s, ← W.attr "exc_text" record]
    else pure s
  if (← W.truth (← W.attr "stack_info" record)) = true then
    let s ← endLine W s
    W.call "_ + _" [s, ← W.call "_.formatStack(_)" [self, ← W.attr "stack_info" record]]
  else return s
/-- Lib/logging/__init__.py:740-748 -/
def buffInit : O × Option O → M U O Unit := fun (self, f) => do
  let f := f.getD W.none
  if (← W.truth f) = true then W.setattr "linefmt" self f else W.setattr "linefmt" self (W.glob "_defaultFormatter")
/-- Lib/logging/__init__.py:750-754, 756-760 -/
def noText : O × O → M U O O := fun _ => return W.s ""
/-- Lib/logging/__init__.py:762-772 -/
def buffFormat (n : Nat) : O × O → M U O O := fun (self, records) => do
  if 0 < (← W.num "len(_)" [records]) then
    let r ← W.call "_ + _" [W.s "", ← W.call "_.formatHeader(_)" [self, records]]
    let r ← over W n records r fun r x => do W.call "_ + _" [r, ← W.call "_.format(_)" [← W.attr "linefmt" self, x]]
    W.call "_ + _" [r, ← W.call "_.formatFooter(_)" [self, records]]
  else return W.s ""
end
end PyLean.TextLibs.Lg
