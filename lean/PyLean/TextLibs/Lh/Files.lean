import PyLean.TextLibs.Lg.Hand

/-!
Lib/logging/handlers.py:51-549, CPython 3.15.2: the handlers that write to files, over the world of steps of Sh/Base.lean with the words of Lg/Base.lean. `os`, `time`, `io`, `re`, `logging` and the other classes of the file are the outside.
A number of an object (a size, a time, a count) is any object, and its arithmetic and comparisons are steps; `a += b` is the step `_ += _`.
-/

namespace PyLean.TextLibs.Lh

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg
open PyLean.TextLibs.Op (fmt join over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

structure RotArgs (O : Type) where
  filename : O
  mode : O
  encoding : Option O
  delay : Option O
  errors : Option O
/-- Lib/logging/handlers.py:60-69 -/
def rotBaseInit : O × RotArgs O → M U O Unit := fun (self, a) => do
  do_ W "logging.FileHandler.__init__(_, _, mode=_, encoding=_, delay=_, errors=_)" [self, a.filename, a.mode, a.encoding.getD W.none, a.delay.getD (W.bool false), a.errors.getD W.none]
  W.setattr "mode" self a.mode
  W.setattr "encoding" self (a.encoding.getD W.none)
  W.setattr "errors" self (a.errors.getD W.none)
/-- Lib/logging/handlers.py:71-83 -/
def rotBaseEmit : O × O → M U O Unit := fun (self, record) =>
  tryX (do
      if (← asks W "_.shouldRollover(_)" [self, record]) = true then do_ W "_.doRollover()" [self]
      do_ W "logging.FileHandler.emit(_, _)" [self, record])
    (on W "Exception" fun _ => do_ W "_.handleError(_)" [self, record])
/-- Lib/logging/handlers.py:85-102 -/
def rotationFilename : O × O → M U O O := fun (self, name) => do
  if (← W.test "callable(_)" [← W.attr "namer" self]) = false then return name else W.call "_(_)" [← W.attr "namer" self, name]
/-- Lib/logging/handlers.py:104-123 -/
def rotate : O × O × O → M U O Unit := fun (self, src, dst) => do
  if (← W.test "callable(_)" [← W.attr "rotator" self]) = false then
    if (← asks W "os.path.exists(_)" [src]) = true then do_ W "os.rename(_, _)" [src, dst]
  else do_ W "_(_, _)" [← W.attr "rotator" self, src, dst]

/-! ### RotatingFileHandler -/

structure SizeArgs (O : Type) where
  filename : O
  mode : Option O
  maxBytes : Option O
  backupCount : Option O
  encoding : Option O
  delay : Option O
  errors : Option O
/-- `if "b" not in mode: encoding = io.text_encoding(encoding)` -/
def textEncoding (mode encoding : O) : M U O O := do if (← W.test "_ in _" [W.s "b", mode]) = false then W.call "io.text_encoding(_)" [encoding] else return encoding
/-- Lib/logging/handlers.py:130-164 -/
def sizeInit : O × SizeArgs O → M U O Unit := fun (self, a) => do
  let maxBytes := a.maxBytes.getD (W.int 0)
  let mode := if (← W.test "_ > _" [maxBytes, W.int 0]) = true then W.s "a" else a.mode.getD (W.s "a")
  let encoding ← textEncoding W mode (a.encoding.getD W.none)
  do_ W "BaseRotatingHandler.__init__(_, _, _, encoding=_, delay=_, errors=_)" [self, a.filename, mode, encoding, a.delay.getD (W.bool false), a.errors.getD W.none]
  W.setattr "maxBytes" self maxBytes
  W.setattr "backupCount" self (a.backupCount.getD (W.int 0))
/-- `if self.stream: self.stream.close(); self.stream = None` -/
def closeStream (self : O) : M U O Unit := do
  if (← W.truth (← W.attr "stream" self)) = true then
    do_ W "_.close()" [← W.attr "stream" self]
    W.setattr "stream" self W.none
/-- `if not self.delay: self.stream = self._open()` -/
def openStream (self : O) : M U O Unit := do
  if (← W.truth (← W.attr "delay" self)) = false then W.setattr "stream" self (← W.call "_._open()" [self])
/-- `self.rotation_filename("%s.%d" % (self.baseFilename, i))` -/
def numbered (self i : O) : M U O O := do W.call "_.rotation_filename(_)" [self, ← W.call "_ % _" [W.s "%s.%d", W.tup [← W.attr "baseFilename" self, i]]]
/-- Lib/logging/handlers.py:175-181: the file `i` becomes the file `i + 1`. -/
def shift (self i : O) : M U O Unit := do
  let sfn ← numbered W self i
  let b ← W.attr "baseFilename" self
  let dfn ← W.call "_.rotation_filename(_)" [self, ← W.call "_ % _" [W.s "%s.%d", W.tup [b, ← W.call "_ + _" [i, W.int 1]]]]
  if (← asks W "os.path.exists(_)" [sfn]) = true then
    if (← asks W "os.path.exists(_)" [dfn]) = true then do_ W "os.remove(_)" [dfn]
    do_ W "os.rename(_, _)" [sfn, dfn]
/-- Lib/logging/handlers.py:174-185 -/
def backups (n : Nat) (self : O) : M U O Unit := do
  let c ← W.call "_ - _" [← W.attr "backupCount" self, W.int 1]
  over W n (← W.call "range(_, _, _)" [c, W.int 0, W.int (-1)]) () fun _ i => shift W self i
  let dfn ← W.call "_.rotation_filename(_)" [self, ← W.call "_ + _" [← W.attr "baseFilename" self, W.s ".1"]]
  if (← asks W "os.path.exists(_)" [dfn]) = true then do_ W "os.remove(_)" [dfn]
  do_ W "_.rotate(_, _)" [self, ← W.attr "baseFilename" self, dfn]
/-- Lib/logging/handlers.py:166-187 -/
def sizeRollover (n : Nat) : O → M U O Unit := fun self => do
  closeStream W self
  if (← W.test "_ > _" [← W.attr "backupCount" self, W.int 0]) = true then backups W n self
  openStream W self
/-- `os.path.exists(self.baseFilename) and not os.path.isfile(self.baseFilename)` -/
def notRegular (self : O) : M U O Bool := Lg.andM (do asks W "os.path.exists(_)" [← W.attr "baseFilename" self]) (do return !(← asks W "os.path.isfile(_)" [← W.attr "baseFilename" self]))
/-- Lib/logging/handlers.py:199-213: with a stream and a limit -/
def sizeFull (self record : O) : M U O O := do
  let pos ← tryX (do return some (← W.call "_.tell()" [← W.attr "stream" self])) (on W "io.UnsupportedOperation" fun _ => return none)
  match pos with
  | none => return W.bool false
  | some pos =>
    if (← W.truth pos) = false then return W.bool false else
    let msg ← fmt W "%s\n" (← W.call "_.format(_)" [self, record])
    let e ← W.call "_ + _" [pos, W.int (← W.num "len(_)" [msg])]
    if (← W.test "_ >= _" [e, ← W.attr "maxBytes" self]) = true then
      if (← notRegular W self) = true then return W.bool false else return W.bool true
    else return W.bool false
/-- Lib/logging/handlers.py:189-213 -/
def sizeShould : O × O → M U O O := fun (self, record) => do
  if W.isNone (← W.attr "stream" self) = true then W.setattr "stream" self (← W.call "_._open()" [self])
  if (← W.test "_ > _" [← W.attr "maxBytes" self, W.int 0]) = true then sizeFull W self record else return W.bool false

/-! ### TimedRotatingFileHandler -/

structure TimeArgs (O : Type) where
  filename : O
  when_ : Option O
  interval : Option O
  backupCount : Option O
  encoding : Option O
  delay : Option O
  utc : Option O
  atTime : Option O
  errors : Option O
/-- `self.interval = i; self.suffix = t; extMatch = r"(?<!\d)" + p + r"(?!\d)"` -/
def period (self : O) (i : Int) (suffix pattern : String) : M U O O := do
  W.setattr "interval" self (W.int i)
  W.setattr "suffix" self (W.s suffix)
  return W.str (cs "(?<!\\d)" ++ cs pattern ++ cs "(?!\\d)")
/-- `self.when == t` -/
def whenIs (self : O) (t : String) : M U O Bool := do W.test "_ == _" [← W.attr "when" self, W.s t]
/-- `self.when.startswith('W')` -/
def weekly (self : O) : M U O Bool := do asks W "_.startswith(_)" [← W.attr "when" self, W.s "W"]
/-- `self.when[1]` -/
def dayChar (self : O) : M U O O := do W.call "_[_]" [← W.attr "when" self, W.int 1]
/-- Lib/logging/handlers.py:262-269 -/
def weekPeriod (self : O) : M U O O := do
  W.setattr "interval" self (W.int 604800)
  if (← W.num "len(_)" [← W.attr "when" self]) ≠ 2 then failF W "ValueError" "You must specify a day for weekly rollover from 0 to 6 (0 is Monday): %s" (← W.attr "when" self)
  else if (← Lg.orM (do W.test "_ < _" [← dayChar W self, W.s "0"]) (do W.test "_ > _" [← dayChar W self, W.s "6"])) = true then failF W "ValueError" "Invalid day specified for weekly rollover: %s" (← W.attr "when" self)
  else
    W.setattr "dayOfWeek" self (← W.call "int(_)" [← dayChar W self])
    W.setattr "suffix" self (W.s "%Y-%m-%d")
    return W.s "(?<!\\d)\\d{4}-\\d{2}-\\d{2}(?!\\d)"
/-- Lib/logging/handlers.py:245-271 -/
def whenPeriod (self : O) : M U O O := do
  if (← whenIs W self "S") = true then period W self 1 "%Y-%m-%d_%H-%M-%S" "\\d{4}-\\d{2}-\\d{2}_\\d{2}-\\d{2}-\\d{2}"
  else if (← whenIs W self "M") = true then period W self 60 "%Y-%m-%d_%H-%M" "\\d{4}-\\d{2}-\\d{2}_\\d{2}-\\d{2}"
  else if (← whenIs W self "H") = true then period W self 3600 "%Y-%m-%d_%H" "\\d{4}-\\d{2}-\\d{2}_\\d{2}"
  else if (← Lg.orM (whenIs W self "D") (whenIs W self "MIDNIGHT")) = true then period W self 86400 "%Y-%m-%d" "\\d{4}-\\d{2}-\\d{2}"
  else if (← weekly W self) = true then weekPeriod W self
  else failF W "ValueError" "Invalid rollover interval specified: %s" (← W.attr "when" self)
/-- Lib/logging/handlers.py:223-288 -/
def timedInit : O × TimeArgs O → M U O Unit := fun (self, a) => do
  let encoding ← W.call "io.text_encoding(_)" [a.encoding.getD W.none]
  do_ W "BaseRotatingHandler.__init__(_, _, _, encoding=_, delay=_, errors=_)" [self, a.filename, W.s "a", encoding, a.delay.getD (W.bool false), a.errors.getD W.none]
  W.setattr "when" self (← W.call "_.upper()" [a.when_.getD (W.s "h")])
  W.setattr "backupCount" self (a.backupCount.getD (W.int 0))
  W.setattr "utc" self (a.utc.getD (W.bool false))
  W.setattr "atTime" self (a.atTime.getD W.none)
  let ext ← whenPeriod W self
  W.setattr "extMatch" self (← W.call "re.compile(_, _)" [ext, W.glob "re.ASCII"])
  W.setattr "interval" self (← W.call "_ * _" [← W.attr "interval" self, a.interval.getD (W.int 1)])
  let filename ← W.attr "baseFilename" self
  let t ← if (← asks W "os.path.exists(_)" [filename]) = true then W.attr "st_mtime" (← W.call "os.stat(_)" [filename]) else W.call "time.time()" []
  W.setattr "rolloverAt" self (← W.call "_.computeRollover(_)" [self, ← W.call "int(_)" [t]])
/-- `(h * 60 + m) * 60 + s` where the three are asked for as they are needed -/
def seconds (h m s : M U O O) : M U O O := do
  let a ← W.call "_ * _" [← h, W.int 60]
  let b ← W.call "_ + _" [a, ← m]
  let c ← W.call "_ * _" [b, W.int 60]
  W.call "_ + _" [c, ← s]
/-- Lib/logging/handlers.py:308-326: the seconds up to the next time of day at which a file ends, and the day of the week that is at its start -/
def toNext (self t : O) : M U O (O × O) := do
  let hour ← W.call "_[_]" [t, W.int 3]
  let minute ← W.call "_[_]" [t, W.int 4]
  let second ← W.call "_[_]" [t, W.int 5]
  let day ← W.call "_[_]" [t, W.int 6]
  let ts ← if W.isNone (← W.attr "atTime" self) = true then pure (W.int 86400) else
    seconds W (do W.attr "hour" (← W.attr "atTime" self)) (do W.attr "minute" (← W.attr "atTime" self)) (do W.attr "second" (← W.attr "atTime" self))
  let r ← W.call "_ - _" [ts, ← seconds W (pure hour) (pure minute) (pure second)]
  if (← W.test "_ <= _" [r, W.int 0]) = true then
    let r ← W.call "_ += _" [r, W.int 86400]
    return (r, ← W.call "_ % _" [← W.call "_ + _" [day, W.int 1], W.int 7])
  else return (r, day)
/-- Lib/logging/handlers.py:346-349 -/
def daysToWait (self day : O) : M U O O := do
  if (← W.test "_ < _" [day, ← W.attr "dayOfWeek" self]) = true then W.call "_ - _" [← W.attr "dayOfWeek" self, day]
  else
    let a ← W.call "_ - _" [W.int 6, day]
    W.call "_ + _" [← W.call "_ + _" [a, ← W.attr "dayOfWeek" self], W.int 1]
/-- Lib/logging/handlers.py:343-353: the days up to the day of the week, and all but the first of the intervals -/
def addDays (self day result : O) : M U O O := do
  if (← weekly W self) = true then
    let result ← if (← W.test "_ != _" [day, ← W.attr "dayOfWeek" self]) = true then W.call "_ += _" [result, ← W.call "_ * _" [← daysToWait W self day, W.int 86400]] else pure result
    W.call "_ += _" [result, ← W.call "_ - _" [← W.attr "interval" self, W.int 604800]]
  else W.call "_ += _" [result, ← W.call "_ - _" [← W.attr "interval" self, W.int 86400]]
/-- `time.localtime(t)[-1]` -/
def isDst (t : O) : M U O O := do W.call "_[_]" [← W.call "time.localtime(_)" [t], W.int (-1)]
/-- Lib/logging/handlers.py:355-364 -/
def dstShift (t result : O) : M U O O := do
  let now ← W.call "_[_]" [t, W.int (-1)]
  let then_ ← isDst W result
  if (← W.test "_ != _" [now, then_]) = true then
    if (← W.truth now) = false then
      if (← W.truth (← isDst W (← W.call "_ - _" [result, W.int 3600]))) = false then W.call "_ += _" [result, W.int 0] else W.call "_ += _" [result, W.int (-3600)]
    else W.call "_ += _" [result, W.int 3600]
  else return result
/-- Lib/logging/handlers.py:304-364 -/
def nextDay (self now : O) : M U O O := do
  let t ← if (← W.truth (← W.attr "utc" self)) = true then W.call "time.gmtime(_)" [now] else W.call "time.localtime(_)" [now]
  let (r, day) ← toNext W self t
  let result ← addDays W self day (← W.call "_ + _" [now, r])
  if (← W.truth (← W.attr "utc" self)) = false then dstShift W t result else return result
/-- Lib/logging/handlers.py:290-365 -/
def computeRollover : O × O → M U O O := fun (self, now) => do
  let result ← W.call "_ + _" [now, ← W.attr "interval" self]
  if (← Lg.orM (whenIs W self "MIDNIGHT") (weekly W self)) = true then nextDay W self now else return result
/-- `int(time.time())` -/
def wholeNow : M U O O := do W.call "int(_)" [← W.call "time.time()" []]
/-- Lib/logging/handlers.py:367-384 -/
def timedShould : O × O → M U O O := fun (self, _) => do
  let t ← wholeNow W
  if (← W.test "_ >= _" [t, ← W.attr "rolloverAt" self]) = true then
    if (← notRegular W self) = true then
      W.setattr "rolloverAt" self (← W.call "_.computeRollover(_)" [self, t])
      return W.bool false
    else return W.bool true
  else return W.bool false
/-- Lib/logging/handlers.py:396-402 -/
def matchPlain (n : Nat) (self dir base names : O) : M U O (List O) := do
  let pre ← W.call "_ + _" [base, W.s "."]
  let k ← W.num "len(_)" [pre]
  over W n names [] fun r f => do
    if (← W.test "_ == _" [← W.call "_[:_]" [f, W.int k], pre]) = true then
      let suffix ← W.call "_[_:]" [f, W.int k]
      if (← asks W "_.fullmatch(_)" [← W.attr "extMatch" self, suffix]) = true then return r ++ [← W.call "os.path.join(_, _)" [dir, f]] else return r
    else return r
/-- Lib/logging/handlers.py:409-415: whether the handler can have made the name -/
def matchNamed (n : Nat) (self f : O) : M U O Bool := do
  let m ← W.call "_.search(_)" [← W.attr "extMatch" self, f]
  whileX W (fun m => do
    if (← W.truth m) = false then return .inr false else
    let g ← W.attr "namer" self
    let t ← W.call "_ + _" [← W.attr "baseFilename" self, W.s "."]
    let dfn ← W.call "_(_)" [g, ← W.call "_ + _" [t, ← W.call "_[_]" [m, W.int 0]]]
    if (← W.test "_ == _" [← W.call "os.path.basename(_)" [dfn], f]) = true then return .inr true
    else
      let e ← W.attr "extMatch" self
      return .inl (← W.call "_.search(_, _)" [e, f, ← W.call "_ + _" [← W.call "_.start()" [m], W.int 1]])) n m
/-- Lib/logging/handlers.py:386-422. `result.sort()` is the step `_.sort()`, which gives the list in its new order. -/
def filesToDelete (n : Nat) : O → M U O O := fun self => do
  let (dir, base) ← W.pair (← W.call "os.path.split(_)" [← W.attr "baseFilename" self])
  let names ← W.call "os.listdir(_)" [dir]
  let result ← if W.isNone (← W.attr "namer" self) = true then matchPlain W n self dir base names
    else over W n names [] fun r f => do if (← matchNamed W n self f) = true then return r ++ [← W.call "os.path.join(_, _)" [dir, f]] else return r
  if (← W.test "_ < _" [W.int result.length, ← W.attr "backupCount" self]) = true then return W.lst []
  else
    let l ← W.call "_.sort()" [W.lst result]
    let k ← W.num "len(_)" [l]
    W.call "_[:_]" [l, ← W.call "_ - _" [W.int k, ← W.attr "backupCount" self]]
/-- Lib/logging/handlers.py:434-446: the time at which the file that ends now began, as a tuple of the clock -/
def startTuple (self now : O) : M U O O := do
  let t ← W.call "_ - _" [← W.attr "rolloverAt" self, ← W.attr "interval" self]
  if (← W.truth (← W.attr "utc" self)) = true then W.call "time.gmtime(_)" [t]
  else
    let tt ← W.call "time.localtime(_)" [t]
    let dstNow ← isDst W now
    let dstThen ← W.call "_[_]" [tt, W.int (-1)]
    if (← W.test "_ != _" [dstNow, dstThen]) = true then
      if (← W.truth dstNow) = true then W.call "time.localtime(_)" [← W.call "_ + _" [t, W.int 3600]] else W.call "time.localtime(_)" [← W.call "_ + _" [t, W.int (-3600)]]
    else return tt
/-- Lib/logging/handlers.py:424-462 -/
def timedRollover (n : Nat) : O → M U O Unit := fun self => do
  let now ← wholeNow W
  let tt ← startTuple W self now
  let b ← W.call "_ + _" [← W.attr "baseFilename" self, W.s "."]
  let dfn ← W.call "_.rotation_filename(_)" [self, ← W.call "_ + _" [b, ← W.call "time.strftime(_, _)" [← W.attr "suffix" self, tt]]]
  W.setattr "rolloverAt" self (← W.call "_.computeRollover(_)" [self, now])
  if (← asks W "os.path.exists(_)" [dfn]) = false then
    closeStream W self
    do_ W "_.rotate(_, _)" [self, ← W.attr "baseFilename" self, dfn]
    if (← W.test "_ > _" [← W.attr "backupCount" self, W.int 0]) = true then over W n (← W.call "_.getFilesToDelete()" [self]) () fun _ f => do_ W "os.remove(_)" [f]
    openStream W self

/-! ### WatchedFileHandler -/

/-- Lib/logging/handlers.py:483-491 -/
def watchedInit : O × FileArgs O → M U O Unit := fun (self, a) => do
  let mode := a.mode.getD (W.s "a")
  let encoding ← textEncoding W mode (a.encoding.getD W.none)
  do_ W "logging.FileHandler.__init__(_, _, mode=_, encoding=_, delay=_, errors=_)" [self, a.filename, mode, encoding, a.delay.getD (W.bool false), a.errors.getD W.none]
  W.setattr "dev" self (W.int (-1))
  W.setattr "ino" self (W.int (-1))
  do_ W "_._statstream()" [self]
/-- Lib/logging/handlers.py:493-498 -/
def statStream : O → M U O Unit := fun self => do
  if W.isNone (← W.attr "stream" self) = false then
    let st ← W.call "os.fstat(_)" [← W.call "_.fileno()" [← W.attr "stream" self]]
    W.setattr "dev" self (← W.attr "st_dev" st)
    W.setattr "ino" self (← W.attr "st_ino" st)
/-- Lib/logging/handlers.py:515-522 -/
def changed (self : O) : M U O Bool :=
  tryX (do
      let st ← W.call "os.stat(_)" [← W.attr "baseFilename" self]
      Lg.orM (do W.test "_ != _" [← W.attr "st_dev" st, ← W.attr "dev" self]) (do W.test "_ != _" [← W.attr "st_ino" st, ← W.attr "ino" self]))
    (on W "FileNotFoundError" fun _ => return true)
/-- Lib/logging/handlers.py:500-534 -/
def reopenIfNeeded : O → M U O Unit := fun self => do
  if W.isNone (← W.attr "stream" self) = false then
    if (← changed W self) = true then
      do_ W "_.flush()" [← W.attr "stream" self]
      do_ W "_.close()" [← W.attr "stream" self]
      W.setattr "stream" self W.none
      W.setattr "stream" self (← W.call "_._open()" [self])
      do_ W "_._statstream()" [self]
/-- Lib/logging/handlers.py:536-549 -/
def watchedEmit : O × O → M U O Unit := fun (self, record) => do
  let ok ← tryX (do do_ W "_.reopenIfNeeded()" [self]; return true) (on W "Exception" fun _ => do do_ W "_.handleError(_)" [self, record]; return false)
  if ok = true then do_ W "logging.FileHandler.emit(_, _)" [self, record]
end
end PyLean.TextLibs.Lh
