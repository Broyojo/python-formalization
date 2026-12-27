import PyLean.TextLibs.Lg.Logger

/-! What the manager, the loggers and the adapters of Lib/logging/__init__.py do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join RaiseF OneOf Over)
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries cs tries_congr)

section
variable {U O : Type} (W : World U O)

/-- `loggerMap` is a new dict with the logger as its one key. -/
def PlaceInitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after d := W.call "{_: None}" [a.2]; Go h (W.setattr "loggerMap" a.1 d) s k
theorem placeInit_only : Only (fun a s R => PlaceInitIs W a s (Ret R) (Err R)) (placeInit W) := by same PlaceInitIs placeInit []
/-- The logger becomes a key of `loggerMap`, unless it is one. -/
def PlaceAppendIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after d := W.attr "loggerMap" a.1; after b := W.test "_ in _" [a.2, d]; if b = false then (after d := W.attr "loggerMap" a.1; then! W.call "_[_] = _" [d, a.2, W.none]; gives ()) else gives ()
theorem placeAppend_only : Only (fun a s R => PlaceAppendIs W a s (Ret R) (Err R)) (placeAppend W) := by same PlaceAppendIs placeAppend []
/-- TypeError with the name of the class if it is neither Logger nor a subclass of it -/
def CheckClassIs (h : O → U → Prop) (c : O) (s : U) (k : U → Prop) : Prop :=
  after b := W.test "_ != _" [c, W.glob "Logger"]; if b = true then after b := W.test "issubclass(_, Logger)" [c]; if b = false then
      after n := W.attr "__name__" c; after t := W.call "_ + _" [W.s "logger not derived from logging.Logger: ", n]; h (W.exc "TypeError" [t]) s
    else k s else k s
theorem checkClass_is {h : O → U → Prop} {c : O} {s : U} {k : Unit → U → Prop} : Tries (checkClass W c s) k h ↔ CheckClassIs W h c s (k ()) := by unfold checkClass CheckClassIs; push []
/-- The class of the module for new loggers; one that is not a Logger class is TypeError and changes nothing. -/
def SetLoggerClassIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := CheckClassIs W h a s fun s => then! W.call "_loggerClass = _" [a]; gives ()
theorem setLoggerClass_only : Only (fun a s R => SetLoggerClassIs W a s (Ret R) (Err R)) (setLoggerClass W) := by same SetLoggerClassIs setLoggerClass [checkClass_is]
/-- The root, `disable` 0 (through the property), no warning yet, an empty dict, no class and no factory of its own -/
def ManagerInitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, root) := a
  put "root" self root; put "disable" self (W.int 0); put "emittedNoHandlerWarning" self (W.bool false); after d := W.call "{}" []; put "loggerDict" self d; put "loggerClass" self W.none; put "logRecordFactory" self W.none; gives ()
theorem managerInit_only : Only (fun a s R => ManagerInitIs W a s (Ret R) (Err R)) (managerInit W) := by same ManagerInitIs managerInit []
/-- A logger of the class of the manager if that is true, else of the class of the module; its manager is this one, and it is in the dict under its name. -/
def NewLoggerIs (h : O → U → Prop) (self name : O) (s : U) (k : O → U → Prop) : Prop :=
  after c := W.attr "loggerClass" self;
  let make (c : O) (s : U) : Prop := after l := W.call "_(_)" [c, name]; put "manager" l self; after d := W.attr "loggerDict" self; then! W.call "_[_] = _" [d, name, l]; gives l
  after b := W.truth c; if b = true then make c s else Go h (W.call "_loggerClass" []) s make
theorem newLogger_is {h : O → U → Prop} {self name : O} {s : U} {k : O → U → Prop} : Tries (newLogger W self name s) k h ↔ NewLoggerIs W h self name s k := by
  unfold newLogger NewLoggerIs; push [orV, now]
/-- TypeError for a name that is no str. With the lock: what the dict has for the name, if that is no placeholder. Else a new logger, whose children (those of the placeholder, if there was one) and then whose parents are put right. -/
def GetLoggerIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, name) := a
  after b := W.test "isinstance(_, str)" [name]; if b = false then raises "TypeError" (cs "A logger name must be a string") else
  Locked W h s k fun s k h =>
    after d := W.attr "loggerDict" self; after b := W.test "_ in _" [name, d]; if b = true then
      after d := W.attr "loggerDict" self; after r := W.call "_[_]" [d, name]; after b := W.test "isinstance(_, PlaceHolder)" [r]; if b = true then
        NewLoggerIs W h self name s fun l s => then! W.call "_._fixupChildren(_, _)" [self, r, l]; then! W.call "_._fixupParents(_)" [self, l]; gives l
      else gives r
    else NewLoggerIs W h self name s fun l s => then! W.call "_._fixupParents(_)" [self, l]; gives l
theorem getLogger__only : Only (fun a s R => GetLoggerIs W a s (Ret R) (Err R)) (getLogger_ W) := by same GetLoggerIs getLogger_ [newLogger_is]
/-- `_disable` becomes what `_checkLevel` gives for the value. The caches of the loggers stay as they are. -/
def SetDisableIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := PutLevel W h "_disable" a.1 a.2 s k
theorem managerSetDisable_only : Only (fun a s R => SetDisableIs W a s (Ret R) (Err R)) (managerSetDisable W) := by same SetDisableIs managerSetDisable []
/-- The class of this manager for new loggers, with the same check -/
def ManagerSetClassIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := CheckClassIs W h a.2 s fun s => Go h (W.setattr "loggerClass" a.1 a.2) s k
theorem managerSetClass_only : Only (fun a s R => ManagerSetClassIs W a s (Ret R) (Err R)) (managerSetClass W) := by same ManagerSetClassIs managerSetClass [checkClass_is]
/-- One name above the logger: a new placeholder with the logger if the dict does not have it; the logger there is the parent; a placeholder there gets the logger; anything else is AssertionError. -/
def ParentStepIs (h : O → U → Prop) (self l rv sub : O) (s : U) (k : O → U → Prop) : Prop :=
  after d := W.attr "loggerDict" self; after b := W.test "_ in _" [sub, d]; if b = false then
    after p := W.call "PlaceHolder(_)" [l]; after d := W.attr "loggerDict" self; then! W.call "_[_] = _" [d, sub, p]; gives rv
  else after d := W.attr "loggerDict" self; after x := W.call "_[_]" [d, sub]; after b := W.test "isinstance(_, Logger)" [x]; if b = true then gives x else
    after b := W.test "isinstance(_, PlaceHolder)" [x]; if b = false then h (W.exc "AssertionError" []) s else then! W.call "_.append(_)" [x, l]; gives rv
theorem parentStep_is {h : O → U → Prop} {self l rv sub : O} {s : U} {k : O → U → Prop} : Tries (parentStep W self l rv sub s) k h ↔ ParentStepIs W h self l rv sub s k := by unfold parentStep ParentStepIs; push []
/-- The names above the logger are those before a dot, from the last dot to the first. The next dot is looked for in `[0, i - 1)`, so the one directly before the last is passed over; a dot at 0 ends it. The first logger that is found is the parent, and
ends it; without one it is the root. -/
def FixupParentsIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, l) := a
  after name := W.attr "name" l; after i := W.num "_.rfind(_)" [name, W.s "."];
  While W h (fun (x : Int × O) s (k : (Int × O) ⊕ O → U → Prop) => if decide (0 < x.1) = true then
      after b := W.truth x.2; if (!b) = true then
        after sub := W.call "_[:_]" [name, W.int x.1]; ParentStepIs W h self l x.2 sub s fun rv s => after i := W.num "_.rfind(_, _, _)" [name, W.s ".", W.int 0, W.int (x.1 - 1)]; gives (.inl (i, rv))
      else gives (.inr x.2)
    else gives (.inr x.2)) n (i, W.none) s fun rv s =>
  after b := W.truth rv; if b = false then after r := W.attr "root" self; Go h (W.setattr "parent" l r) s k else Go h (W.setattr "parent" l rv) s k
theorem fixupParents_only (n : Nat) : Only (fun a s R => FixupParentsIs W n a s (Ret R) (Err R)) (fixupParents W n) := by same FixupParentsIs fixupParents [parentLoop, parentStep_is]
/-- Each logger of the placeholder whose parent's name does not begin with the name of the new logger gets the new one as its parent, and the new one gets the old parent. The manager is not looked at. -/
def FixupChildrenIs (n : Nat) (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (_, ph, l) := a
  after name := W.attr "name" l; after m := W.num "len(_)" [name]; after d := W.attr "loggerMap" ph; after ks := W.call "_.keys()" [d];
  Over W h n ks () (fun _ c s k => after p := W.attr "parent" c; after x := W.attr "name" p; after x := W.call "_[:_]" [x, W.int m]; after b := W.test "_ != _" [x, name];
    if b = true then (after p := W.attr "parent" c; put "parent" l p; Go h (W.setattr "parent" c l) s k) else gives ()) s k
theorem fixupChildren_only (n : Nat) : Only (fun a s R => FixupChildrenIs W n a s (Ret R) (Err R)) (fixupChildren W n) := by same FixupChildrenIs fixupChildren []
/-- With the lock: the cache of each Logger in the dict is emptied, then that of the root; placeholders are passed over. -/
def ClearCacheIs (n : Nat) (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Locked W h s k fun s k h =>
  after d := W.attr "loggerDict" a; after l := W.call "_.values()" [d]; Over W h n l () (fun _ x s k => after b := W.test "isinstance(_, Logger)" [x];
    if b = true then (after c := W.attr "_cache" x; then! W.call "_.clear()" [c]; gives ()) else gives ()) s fun _ s => after r := W.attr "root" a; after c := W.attr "_cache" r; then! W.call "_.clear()" [c]; gives ()
theorem clearCache_only (n : Nat) : Only (fun a s R => ClearCacheIs W n a s (Ret R) (Err R)) (clearCache W n) := by same ClearCacheIs clearCache []

/-! ### Logger -/

/-- What Filterer does; the name; the checked level, NOTSET (0) if none is given; no parent; `propagate` true; a new list of handlers; not disabled; an empty cache. A bad level leaves the rest undone. -/
def LoggerInitIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, name, level) := a
  then! W.call "Filterer.__init__(_)" [self]; put "name" self name; PutLevel W h "level" self (level.getD (W.int 0)) s fun _ s => put "parent" self W.none; put "propagate" self (W.bool true);
  after l := W.call "[]" []; put "handlers" self l; put "disabled" self (W.bool false); after d := W.call "{}" []; put "_cache" self d; gives ()
theorem loggerInit_only : Only (fun a s R => LoggerInitIs W a s (Ret R) (Err R)) (loggerInit W) := by same LoggerInitIs loggerInit []
/-- The checked level, then the manager empties all caches. A bad level changes nothing. -/
def LoggerSetLevelIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  PutLevel W h "level" a.1 a.2 s fun _ s => after m := W.attr "manager" a.1; then! W.call "_._clear_cache()" [m]; gives ()
theorem loggerSetLevel_only : Only (fun a s R => LoggerSetLevelIs W a s (Ret R) (Err R)) (loggerSetLevel W) := by same LoggerSetLevelIs loggerSetLevel []
/-- `_log` with the level `l`, the message, the tuple of the arguments as one, and the keyword arguments passed on, if the logger is enabled for `l`; else nothing. -/
def LogAtIs (l : Int) (a : O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, msg, args, kw) := a
  ask b := "_.isEnabledFor(_)" [self, W.int l]; if b = true then (then! W.call "_._log(_, _, _, **_)" [self, W.int l, msg, args, kw]; gives ()) else gives ()
theorem logAt_only (l : Int) : Only (fun a s R => LogAtIs W l a s (Ret R) (Err R)) (logAt W l) := by same LogAtIs logAt []
/-- A DeprecationWarning for the caller, then `warning` with all that was given; if the warning raises, nothing is logged. -/
def WarnIs (a : O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, msg, args, kw) := a
  then! W.call "_.warn(_, _, _)" [W.glob "warnings", W.s "The 'warn' method is deprecated, use 'warning' instead", W.glob "DeprecationWarning", W.int 2]; then! W.call "_.warning(_, *_, **_)" [self, msg, args, kw]; gives ()
theorem warn_only : Only (fun a s R => WarnIs W a s (Ret R) (Err R)) (warn_ W) := by
  have e : cs "The 'warn' " ++ cs "method" ++ cs " is deprecated, use 'warning' instead" = cs "The 'warn' method is deprecated, use 'warning' instead" := by decide +kernel
  same WarnIs warn_ [oldWarn, e]
/-- `error` with `exc_info` as it is given, True if it is left out -/
def ExceptionIs (a : O × O × O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, msg, args, kw, e) := a
  then! W.call "_.error(_, *_, exc_info=_, **_)" [self, msg, args, e.getD (W.bool true), kw]; gives ()
theorem exception_only : Only (fun a s R => ExceptionIs W a s (Ret R) (Err R)) (exception_ W) := by same ExceptionIs exception_ []
/-- The call `n` with all arguments as they are given; its value is dropped. -/
def PassIs {A : Type} (n : String) (l : A → List O) (a : A) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call n (l a); gives ()
theorem fatal_only : Only (fun a s R => PassIs W "_.critical(_, *_, **_)" (fun (a : O × O × O × O) => [a.1, a.2.1, a.2.2.1, a.2.2.2]) a s (Ret R) (Err R)) (fatal_ W) := by same PassIs fatal_ []
/-- A level that is no int is TypeError if `raiseExceptions` is true, and nothing at all if not. Else `_log` with all that was given, if the logger is enabled for the level. -/
def LogIs (a : O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, level, msg, args, kw) := a
  after b := W.test "isinstance(_, int)" [level]; if b = false then now? b := "raiseExceptions"; if b = true then raises "TypeError" (cs "level must be an integer") else gives ()
  else ask b := "_.isEnabledFor(_)" [self, level]; if b = true then (then! W.call "_._log(_, _, _, **_)" [self, level, msg, args, kw]; gives ()) else gives ()
theorem log_only : Only (fun a s R => LogIs W a s (Ret R) (Err R)) (log_ W) := by same LogIs log_ []
/-- A header and what `print_stack` writes for the frame, less one newline at the end; the buffer is closed in each outcome. -/
def StackTextIs (h : O → U → Prop) (f : O) (s : U) (k : O → U → Prop) : Prop :=
  after m := W.call "io.StringIO()" []; Within W h m s k fun sio s k h => then! W.call "_.write(_)" [sio, W.s "Stack (most recent call last):\n"]; then! W.call "traceback.print_stack(_, file=_)" [f, sio];
    after t := W.call "_.getvalue()" [sio]; after e := W.call "_[_]" [t, W.int (-1)]; after b := W.test "_ == _" [e, W.s "\n"]; if b = true then Go h (W.call "_[:_]" [t, W.int (-1)]) s k else gives t
theorem stackText_is {h : O → U → Prop} {f : O} {s : U} {k : O → U → Prop} : Tries (stackText W f s) k h ↔ StackTextIs W h f s k := by unfold stackText StackTextIs; push []
/-- Without a frame the fixed answer. Else from the frame of the caller up: each frame that is not internal counts one of `stacklevel` (1 if none is given); where the frames end the last one is taken. The answer is the file, the line, the name of the
function, and the text of the stack from that frame if `stack_info` is true, else None. -/
def FindCallerIs (n : Nat) (a : O × Option O × Option Int) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (_, si, level) := a
  after f := W.call "currentframe()" []; if W.isNone f = true then gives (W.tup [W.s "(unknown file)", W.int 0, W.s "(unknown function)", W.none]) else
  While W h (fun (x : O × Int) s (k : (O × Int) ⊕ O → U → Prop) => if 0 < x.2 then
      after g := W.attr "f_back" x.1; if W.isNone g = true then gives (.inr x.1) else ask b := "_is_internal_frame(_)" [g]; if b = false then gives (.inl (g, x.2 - 1)) else gives (.inl (g, x.2))
    else gives (.inr x.1)) n (f, level.getD 1) s fun f s =>
  after co := W.attr "f_code" f;
  let rest (t : O) (s : U) : Prop := after a := W.attr "co_filename" co; after b := W.attr "f_lineno" f; after c := W.attr "co_name" co; gives (W.tup [a, b, c, t])
  after b := W.truth (si.getD (W.bool false)); if b = true then StackTextIs W h f s rest else rest W.none s
theorem findCaller_only (n : Nat) : Only (fun a s R => FindCallerIs W n a s (Ret R) (Err R)) (findCaller W n) := by same FindCallerIs findCaller [callerFrame, stackText_is]
/-- What the record factory of now makes of the arguments. Then each key of `extra`, if that is not None, goes into the dict of the record; `message`, `asctime` and a key that is there already are KeyError, and the ones before it stay. -/
def MakeRecordIs (n : Nat) (a : O × MakeArgs O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let a := a.2
  after f := W.call "_logRecordFactory" []; after r := W.call "_(_, _, _, _, _, _, _, _, _)" [f, a.name, a.level, a.fn, a.lno, a.msg, a.args, a.excInfo, a.func.getD W.none, a.sinfo.getD W.none];
  if W.isNone (a.extra.getD W.none) = false then Over W h n (a.extra.getD W.none) () (fun _ key s k =>
      let bad (s : U) : Prop := RaiseF W h "KeyError" "Attempt to overwrite %r in LogRecord" key s
      OneOf W h key ["message", "asctime"] s fun b s => if b = true then bad s else after d := W.attr "__dict__" r; after b := W.test "_ in _" [key, d]; if b = true then bad s else
      after v := W.call "_[_]" [a.extra.getD W.none, key]; after d := W.attr "__dict__" r; then! W.call "_[_] = _" [d, key, v]; gives ()) s fun _ s => gives r
  else gives r
theorem makeRecord_only (n : Nat) : Only (fun a s R => MakeRecordIs W n a s (Ret R) (Err R)) (makeRecord W n) := by same MakeRecordIs makeRecord [RaiseF]
/-- File, line, function and stack text of the caller by `findCaller`; the fixed ones if `_srcfile` is false, if `findCaller` raises ValueError, or if it gives another number of items than four. -/
def CallerOfIs (h : O → U → Prop) (self si level : O) (s : U) (k : O × O × O × O → U → Prop) : Prop :=
  let no (s : U) : Prop := gives (W.s "(unknown file)", W.int 0, W.s "(unknown function)", W.none)
  now? b := "_srcfile"; if b = true then let h := Exc W "ValueError" (fun _ s => no s) h
    after l := W.call "_.findCaller(_, _)" [self, si, level]; Go h (W.items l) s fun l s => match l with | [a, b, c, d] => gives (a, b, c, d) | _ => no s
  else no s
theorem callerOf_is {h : O → U → Prop} {self si level : O} {s : U} {k : O × O × O × O → U → Prop} : Tries (callerOf W self si level s) k h ↔ CallerOfIs W h self si level s k := by
  unfold callerOf CallerOfIs; push [nowIs, now, NowIs]; nx; nx; split
  · nx; nx; rename_i l _; rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> push []
  · rfl
/-- A false value stays. An exception becomes the triple of its type, itself and its traceback; a tuple stays; any other true value becomes `sys.exc_info()`. -/
def ExcTupleIs (h : O → U → Prop) (e : O) (s : U) (k : O → U → Prop) : Prop :=
  after b := W.truth e; if b = true then after b := W.test "isinstance(_, BaseException)" [e]; if b = true then (after t := W.call "type(_)" [e]; after tb := W.attr "__traceback__" e; gives (W.tup [t, e, tb])) else
    after b := W.test "isinstance(_, tuple)" [e]; if b = false then Go h (W.call "sys.exc_info()" []) s k else gives e
  else gives e
theorem excTuple_is {h : O → U → Prop} {e : O} {s : U} {k : O → U → Prop} : Tries (excTuple W e s) k h ↔ ExcTupleIs W h e s k := by unfold excTuple ExcTupleIs; push []
/-- The caller, then `exc_info`, then the record by `makeRecord` with all that was given, then `handle` with it. -/
def LogLowIs (a : O × LogArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, a) := a
  CallerOfIs W h self (a.stackInfo.getD (W.bool false)) (a.stacklevel.getD (W.int 1)) s fun c s => ExcTupleIs W h (a.excInfo.getD W.none) s fun e s =>
  after n := W.attr "name" self; after r := W.call "_.makeRecord(_, _, _, _, _, _, _, _, _, _)" [self, n, a.level, c.1, c.2.1, a.msg, a.args, e, c.2.2.1, a.extra.getD W.none, c.2.2.2]; then! W.call "_.handle(_)" [self, r]; gives ()
theorem logLow_only : Only (fun a s R => LogLowIs W a s (Ret R) (Err R)) (logLow W) := by same LogLowIs logLow [callerOf_is, excTuple_is]
/-- Nothing if the logger is disabled, whose filters are not asked then, or if its filters say no. Else `callHandlers` with the record, or with the one that the filters gave. -/
def LoggerHandleIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, r) := a
  let go (r : O) (s : U) : Prop := then! W.call "_.callHandlers(_)" [self, r]; gives ()
  after d := W.attr "disabled" self; after b := W.truth d; if b = false then
    after m := W.call "_.filter(_)" [self, r]; after b := W.truth m; if b = true then after b := W.test "isinstance(_, LogRecord)" [m]; if b = true then go m s else go r s else gives ()
  else gives ()
theorem loggerHandle_only : Only (fun a s R => LoggerHandleIs W a s (Ret R) (Err R)) (loggerHandle W) := by same LoggerHandleIs loggerHandle []
/-- With the lock of the module, the handler goes to the end of the list, unless it is in it. -/
def AddHandlerIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Locked W h s k fun s k h =>
  after l := W.attr "handlers" a.1; after b := W.test "_ in _" [a.2, l]; if b = false then (after l := W.attr "handlers" a.1; then! W.call "_.append(_)" [l, a.2]; gives ()) else gives ()
theorem addHandler_only : Only (fun a s R => AddHandlerIs W a s (Ret R) (Err R)) (addHandler W) := by same AddHandlerIs addHandler []
/-- With the lock of the module, a handler that is in the list is removed from a copy, and the copy is the list from now on, so that a loop over the old one is not disturbed. -/
def RemoveHandlerIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Locked W h s k fun s k h =>
  after l := W.attr "handlers" a.1; after b := W.test "_ in _" [a.2, l]; if b = true then
    after l := W.attr "handlers" a.1; after l := W.call "_.copy()" [l]; then! W.call "_.remove(_)" [l, a.2]; Go h (W.setattr "handlers" a.1 l) s k
  else gives ()
theorem removeHandler_only : Only (fun a s R => RemoveHandlerIs W a s (Ret R) (Err R)) (removeHandler W) := by same RemoveHandlerIs removeHandler []
/-- From the logger up: True at the first with a true list of handlers; False at the end, or after a logger without handlers that does not propagate. -/
def HasHandlersIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  While W h (fun c s (k : O ⊕ O → U → Prop) => after b := W.truth c; if b = false then gives (.inr (W.bool false)) else
    after l := W.attr "handlers" c; after b := W.truth l; if b = true then gives (.inr (W.bool true)) else
    after p := W.attr "propagate" c; after b := W.truth p; if b = false then gives (.inr (W.bool false)) else after p := W.attr "parent" c; gives (.inl p)) n a s k
theorem hasHandlers_only (n : Nat) : Only (fun a s R => HasHandlersIs W n a s (Ret R) (Err R)) (hasHandlers W n) := by same HasHandlersIs hasHandlers []
/-- The handlers of one logger in order: each is counted, and gets the record if the level of the record is at or above its own; both levels are read anew each time. -/
def OwnHandlersIs (h : O → U → Prop) (n : Nat) (r c : O) (found : Int) (s : U) (k : Int → U → Prop) : Prop :=
  after l := W.attr "handlers" c; Over W h n l found (fun found x s k => after l := W.attr "levelno" r; after m := W.attr "level" x; after b := W.test "_ >= _" [l, m];
    if b = true then (then! W.call "_.handle(_)" [x, r]; gives (found + 1)) else gives (found + 1)) s k
theorem ownHandlers_is {h : O → U → Prop} {n : Nat} {r c : O} {found : Int} {s : U} {k : Int → U → Prop} : Tries (ownHandlers W n r c found s) k h ↔ OwnHandlersIs W h n r c found s k := by
  unfold ownHandlers OwnHandlersIs; push [Op.over_is]
/-- From the logger up, the handlers of each; after a logger that does not propagate it ends. The number of handlers that were found, those of a higher level too. -/
def UpHandlersIs (h : O → U → Prop) (n : Nat) (self r : O) (s : U) (k : Int → U → Prop) : Prop :=
  While W h (fun (x : O × Int) s (k : (O × Int) ⊕ Int → U → Prop) => after b := W.truth x.1; if b = false then gives (.inr x.2) else OwnHandlersIs W h n r x.1 x.2 s fun found s =>
    after p := W.attr "propagate" x.1; after b := W.truth p; if b = false then gives (.inr found) else after p := W.attr "parent" x.1; gives (.inl (p, found))) n (self, 0) s k
theorem upHandlers_is {h : O → U → Prop} {n : Nat} {self r : O} {s : U} {k : Int → U → Prop} : Tries (upHandlers W n self r s) k h ↔ UpHandlersIs W h n self r s k := by
  unfold upHandlers UpHandlersIs; push [while_is, ownHandlers_is]
/-- The handlers up from the logger. If none was found: a true `lastResort` gets the record if the level is at or above its own; without one, and if `raiseExceptions` is true and the manager has not warned yet, one line goes to `sys.stderr`, and the
manager has warned. -/
def CallHandlersIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, r) := a
  UpHandlersIs W h n self r s fun found s => if found = 0 then
    now? b := "lastResort"; if b = true then
      after l := W.attr "levelno" r; after x := W.call "lastResort" []; after m := W.attr "level" x; after b := W.test "_ >= _" [l, m]; if b = true then (after x := W.call "lastResort" []; then! W.call "_.handle(_)" [x, r]; gives ()) else gives ()
    else now? b := "raiseExceptions"; if b = true then
      after m := W.attr "manager" self; after e := W.attr "emittedNoHandlerWarning" m; after b := W.truth e; if (!b) = true then
        after e := W.call "sys.stderr" []; after n := W.attr "name" self; after t := W.call "_ % _" [W.s "No handlers could be found for logger \"%s\"\n", n]; then! W.call "_.write(_)" [e, t];
        after m := W.attr "manager" self; Go h (W.setattr "emittedNoHandlerWarning" m (W.bool true)) s k
      else gives ()
    else gives ()
  else gives ()
theorem callHandlers_only (n : Nat) : Only (fun a s R => CallHandlersIs W n a s (Ret R) (Err R)) (callHandlers W n) := by same CallHandlersIs callHandlers [upHandlers_is, noHandlers]
/-- The level of the first logger from this one up whose level is true (not 0), read twice; NOTSET (0) if there is none. -/
def EffectiveLevelIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  While W h (fun c s (k : O ⊕ O → U → Prop) => after b := W.truth c; if b = false then gives (.inr (W.int 0)) else
    after l := W.attr "level" c; after b := W.truth l; if b = true then after l := W.attr "level" c; gives (.inr l) else after p := W.attr "parent" c; gives (.inl p)) n a s k
theorem effectiveLevel_only (n : Nat) : Only (fun a s R => EffectiveLevelIs W n a s (Ret R) (Err R)) (effectiveLevel W n) := by same EffectiveLevelIs effectiveLevel []
/-- False for a disabled logger, without the cache. What the cache has for the level. On a KeyError, with the lock: False if the `disable` of the manager is at or above the level, else whether the level is at or above the effective one; the answer goes
into the cache. -/
def IsEnabledForIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, level) := a
  let keep (v : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after c := W.attr "_cache" self; then! W.call "_[_] = _" [c, level, v]; gives v
  let miss := Exc W "KeyError" (fun _ s => Locked W h s k fun s k h =>
    after m := W.attr "manager" self; after d := W.attr "disable" m; ask b := "_ >= _" [d, level]; if b = true then keep (W.bool false) s k h else
    after e := W.call "_.getEffectiveLevel()" [self]; after b := W.call "_ >= _" [level, e]; keep b s k h) h
  after d := W.attr "disabled" self; after b := W.truth d; if b = true then gives (W.bool false) else Go miss (W.attr "_cache" self) s fun c s => Go miss (W.call "_[_]" [c, level]) s k
theorem isEnabledFor_only : Only (fun a s R => IsEnabledForIs W a s (Ret R) (Err R)) (isEnabledFor W) := by same IsEnabledForIs isEnabledFor []
/-- The logger of the manager for `name.suffix`; for the suffix alone if this is the root -/
def GetChildIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, suffix) := a
  let get (x : O) (s : U) : Prop := after m := W.attr "manager" self; Go h (W.call "_.getLogger(_)" [m, x]) s k
  after r := W.attr "root" self; if W.same r self = false then (after n := W.attr "name" self; Go h (W.call "_.join(_)" [W.s ".", W.tup [n, suffix]]) s get) else get suffix s
theorem getChild_only : Only (fun a s R => GetChildIs W a s (Ret R) (Err R)) (getChild W) := by same GetChildIs getChild []
/-- 0 for the root of the manager of the logger; else one more than the dots of its name -/
def HierLevelIs (h : O → U → Prop) (l : O) (s : U) (k : Int → U → Prop) : Prop :=
  after m := W.attr "manager" l; after r := W.attr "root" m; if W.same l r = true then gives 0 else after n := W.attr "name" l; after c := W.num "_.count(_)" [n, W.s "."]; gives (1 + c)
theorem hierLevel_is {h : O → U → Prop} {l : O} {s : U} {k : Int → U → Prop} : Tries (hierLevel W l s) k h ↔ HierLevelIs W h l s k := by unfold hierLevel HierLevelIs; push []
/-- With the lock: the set of the Loggers in the dict whose parent is this one, and that are one level below their parent. -/
def GetChildrenIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after m := W.attr "manager" a; after d := W.attr "loggerDict" m; Locked W h s k fun s k h => after l := W.call "_.values()" [d];
  Over W h n l ([] : List O) (fun r x s k => after b := W.test "isinstance(_, Logger)" [x]; if b = true then
      after p := W.attr "parent" x; if W.same p a = true then HierLevelIs W h x s fun i s => after p := W.attr "parent" x; HierLevelIs W h p s fun j s => if (i == 1 + j) = true then gives (r ++ [x]) else gives r
      else gives r
    else gives r) s fun r s => Go h (W.call "set(_)" [W.lst r]) s k
theorem getChildren_only (n : Nat) : Only (fun a s R => GetChildrenIs W n a s (Ret R) (Err R)) (getChildren W n) := by same GetChildrenIs getChildren [isChild, hierLevel_is]
/-- `<ClassName name (LEVEL)>` for the logger `g`, whose name and effective level are shown, and the class of `self` -/
def LoggerTextIs (h : O → U → Prop) (self g : O) (s : U) (k : O → U → Prop) : Prop :=
  after l := W.call "_.getEffectiveLevel()" [g]; after l := W.call "getLevelName(_)" [l]; ClassName W h self s fun c s => after c := W.text c; after n := W.attr "name" g; after n := W.text n; after l := W.text l;
  gives (W.str (cs "<" ++ c ++ cs " " ++ n ++ cs " (" ++ l ++ cs ")>"))
theorem loggerRepr_only : Only (fun a s R => LoggerTextIs W (Err R) a a s (Ret R)) (loggerRepr W) := by same LoggerTextIs loggerRepr []
/-- `getLogger` and the name; PicklingError if `getLogger` of the name gives another logger -/
def LoggerReduceIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after n := W.attr "name" a; after g := W.call "getLogger(_)" [n]; if W.same g a = false then (then! W.call "import pickle" []; h (W.exc "pickle.PicklingError" [W.s "logger cannot be pickled"]) s) else
  after n := W.attr "name" a; gives (W.tup [W.glob "getLogger", W.tup [n]])
theorem loggerReduce_only : Only (fun a s R => LoggerReduceIs W a s (Ret R) (Err R)) (loggerReduce W) := by same LoggerReduceIs loggerReduce []
/-- What Logger does with the name `root` and the level -/
theorem rootInit_only : Only (fun a s R => PassIs W "Logger.__init__(_, _, _)" (fun (a : O × O) => [a.1, W.s "root", a.2]) a s (Ret R) (Err R)) (rootInit W) := by same PassIs rootInit []
/-- `getLogger` and no arguments, for each logger, which is not looked at; the body is constant. -/
def RootReduceIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := gives (W.tup [W.glob "getLogger", W.tup []])
theorem rootReduce_only : Only (fun a s R => RootReduceIs W a s (Ret R) (Err R)) (rootReduce W) := by same RootReduceIs rootReduce []

/-! ### LoggerAdapter -/

/-- The three attributes as they are given; None and False for those left out -/
def AdapterInitIs (a : O × O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, logger, extra, merge) := a
  put "logger" self logger; put "extra" self (extra.getD W.none); put "merge_extra" self (merge.getD (W.bool false)); gives ()
theorem adapterInit_only : Only (fun a s R => AdapterInitIs W a s (Ret R) (Err R)) (adapterInit W) := by same AdapterInitIs adapterInit []
/-- The message and the keyword arguments as a pair. `extra` of the call is replaced by that of the adapter; with a true `merge_extra` and an `extra` of the call that is not None, it is both together, where a key of the call goes before one of the
adapter, and it stays as it is if the adapter has none. -/
def ProcessIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, msg, kw) := a
  let own (s : U) : Prop := after e := W.attr "extra" self; then! W.call "_[_] = _" [kw, W.s "extra", e]; gives (W.tup [msg, kw])
  after m := W.attr "merge_extra" self; after b := W.truth m; if b = true then after x := W.call "_.get(_)" [kw, W.s "extra"]; if (!W.isNone x) = true then
      after e := W.attr "extra" self; if W.isNone e = false then
        after e := W.attr "extra" self; after x := W.call "_[_]" [kw, W.s "extra"]; after d := W.call "{**_, **_}" [e, x]; then! W.call "_[_] = _" [kw, W.s "extra", d]; gives (W.tup [msg, kw])
      else gives (W.tup [msg, kw])
    else own s else own s
theorem adapterProcess_only : Only (fun a s R => ProcessIs W a s (Ret R) (Err R)) (adapterProcess W) := by same ProcessIs adapterProcess []
theorem adaptAt_only (l : Int) : Only (fun a s R => PassIs W "_.log(_, _, *_, **_)" (fun (a : O × O × O × O) => [a.1, W.int l, a.2.1, a.2.2.1, a.2.2.2]) a s (Ret R) (Err R)) (adaptAt W l) := by same PassIs adaptAt []
theorem adaptException_only : Only (fun a s R => PassIs W "_.log(_, _, *_, exc_info=_, **_)" (fun (a : O × O × O × O × Option O) => [a.1, W.int 40, a.2.1, a.2.2.1, a.2.2.2.2.getD (W.bool true), a.2.2.2.1]) a s (Ret R) (Err R)) (adaptException W) := by
  same PassIs adaptException []
/-- If the adapter is enabled for the level: the message and the keyword arguments go through `process`, and what comes out goes to `log` of the logger with the level and the arguments. -/
def AdaptLogIs (a : O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, level, msg, args, kw) := a
  ask b := "_.isEnabledFor(_)" [self, level]; if b = true then after x := W.call "_.process(_, _)" [self, msg, kw]; Go h (W.pair x) s fun p s => after g := W.attr "logger" self; then! W.call "_.log(_, _, *_, **_)" [g, level, p.1, args, p.2]; gives ()
  else gives ()
theorem adaptLog_only : Only (fun a s R => AdaptLogIs W a s (Ret R) (Err R)) (adaptLog W) := by same AdaptLogIs adaptLog []
/-- What the call `n` on the logger of the adapter gives, with the same arguments -/
def ViaLoggerIs (n : String) (a : O × List O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after g := W.attr "logger" a.1; Go h (W.call n (g :: a.2)) s k
theorem viaLogger_only (n : String) : Only (fun a s R => ViaLoggerIs W n a s (Ret R) (Err R)) (viaLogger W n) := by same ViaLoggerIs viaLogger []
/-- The level of the logger is set; None is the result. -/
def AdaptSetLevelIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after g := W.attr "logger" a.1; then! W.call "_.setLevel(_)" [g, a.2]; gives ()
theorem adaptSetLevel_only : Only (fun a s R => AdaptSetLevelIs W a s (Ret R) (Err R)) (adaptSetLevel W) := by same AdaptSetLevelIs adaptSetLevel []
/-- What `_log` of the logger gives, with all that was given -/
def AdaptLowIs (a : O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, level, msg, args, kw) := a
  after g := W.attr "logger" self; Go h (W.call "_._log(_, _, _, **_)" [g, level, msg, args, kw]) s k
theorem adaptLow_only : Only (fun a s R => AdaptLowIs W a s (Ret R) (Err R)) (adaptLow W) := by same AdaptLowIs adaptLow []
/-- The attribute `n` of the logger -/
def LoggerAttrIs (n : String) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after g := W.attr "logger" a; Go h (W.attr n g) s k
theorem loggerAttr_only (n : String) : Only (fun a s R => LoggerAttrIs W n a s (Ret R) (Err R)) (loggerAttr W n) := by same LoggerAttrIs loggerAttr []
/-- The manager of the logger, not of the adapter, is set. -/
def AdaptSetManagerIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after g := W.attr "logger" a.1; Go h (W.setattr "manager" g a.2) s k
theorem adaptSetManager_only : Only (fun a s R => AdaptSetManagerIs W a s (Ret R) (Err R)) (adaptSetManager W) := by same AdaptSetManagerIs adaptSetManager []
/-- `<ClassName name (LEVEL)>` with the class of the adapter and the name and level of its logger -/
theorem adapterRepr_only : Only (fun a s R => Go (Err R) (W.attr "logger" a) s fun g s => LoggerTextIs W (Err R) a g s (Ret R)) (adapterRepr W) := by same LoggerTextIs adapterRepr []
end
end PyLean.TextLibs.Lg
