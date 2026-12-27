import PyLean.TextLibs.Lg.Fmt

/-! What the functions of Lib/logging/__init__.py:123-772 do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join RaiseF OneOf Over)
open PyLean.CoreLibs.Cli (raise tryX Tries cs tries_congr)

section
variable {U O : Type} (W : World U O)

/-- A copy of the dict from names to levels -/
def LevelNamesIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "_.copy()" [W.glob "_nameToLevel"]) s k
theorem levelNamesMapping_only : Only (fun a s R => LevelNamesIs W a s (Ret R) (Err R)) (levelNamesMapping W) := by same LevelNamesIs levelNamesMapping []
/-- What `_levelToName` has for the level, if that is not None; else what `_nameToLevel` has for it, if that is not None; else `Level %s`. -/
def GetLevelNameIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after r := W.call "_.get(_)" [W.glob "_levelToName", a]; if W.isNone r = false then gives r else
  after r := W.call "_.get(_)" [W.glob "_nameToLevel", a]; if W.isNone r = false then gives r else Go h (W.call "_ % _" [W.s "Level %s", a]) s k
theorem getLevelName_only : Only (fun a s R => GetLevelNameIs W a s (Ret R) (Err R)) (getLevelName W) := by same GetLevelNameIs getLevelName []
/-- With the lock of the module: the name for the level, then the level for the name. What was there before under the other name or level stays. -/
def AddLevelNameIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Locked W h s k fun s k h => then! W.call "_[_] = _" [W.glob "_levelToName", a.1, a.2]; then! W.call "_[_] = _" [W.glob "_nameToLevel", a.2, a.1]; gives ()
theorem addLevelName_only : Only (fun a s R => AddLevelNameIs W a s (Ret R) (Err R)) (addLevelName W) := by same AddLevelNameIs addLevelName []
/-- The frame that called: `f_back` of the frame in the traceback of an exception that is made here -/
def CurrentframeIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.attr "__traceback__" (W.exc "Exception" []); after f := W.attr "tb_frame" t; Go h (W.attr "f_back" f) s k
theorem currentframe_only : Only (fun a s R => CurrentframeIs W a s (Ret R) (Err R)) (currentframe W) := by same CurrentframeIs currentframe []
/-- The file of the code, in the normal case, is `_srcfile`; or it has both `importlib` and `_bootstrap` in it. -/
def IsInternalIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after c := W.attr "f_code" a; after f := W.attr "co_filename" c; after f := W.call "os.path.normcase(_)" [f]; after x := W.call "_srcfile" [];
  after b := W.call "_ == _" [f, x]; after t := W.truth b; if t = true then gives b else
  after t := W.test "_ in _" [W.s "importlib", f]; if t = true then after t := W.test "_ in _" [W.s "_bootstrap", f]; gives (W.bool t) else gives (W.bool false)
theorem isInternal_only : Only (fun a s R => IsInternalIs W a s (Ret R) (Err R)) (isInternal W) := by same IsInternalIs isInternal []
/-- An int is the level itself, whatever it is. A value that is equal to its `str` is looked up in `_nameToLevel`; one that is not there is ValueError with its repr. Anything else is TypeError with its repr. -/
def CheckLevelIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "isinstance(_, int)" [a]; if b = true then gives a else
  after t := W.call "str(_)" [a]; after b := W.test "_ == _" [t, a];
  if b = true then after b := W.test "_ in _" [a, W.glob "_nameToLevel"]; if b = false then RaiseF W h "ValueError" "Unknown level: %r" a s else Go h (W.call "_[_]" [W.glob "_nameToLevel", a]) s k
  else after t := W.repr a; raises "TypeError" (cs "Level not an integer or a valid string: " ++ t)
theorem checkLevel_only : Only (fun a s R => CheckLevelIs W a s (Ret R) (Err R)) (checkLevel W) := by same CheckLevelIs checkLevel [RaiseF]
/-- The lock of the module is acquired and kept. If that raises, whatever it is, the lock is released and the exception goes on; an exception of the release goes in its place. -/
def PrepareForkIs (a : Unit) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Go (fun e s => then! W.call "_.release()" [W.glob "_lock"]; h e s) (W.call "_.acquire()" [W.glob "_lock"]) s fun _ s => gives ()
theorem prepareFork_only : Only (fun a s R => PrepareForkIs W a s (Ret R) (Err R)) (prepareFork W) := by same PrepareForkIs prepareFork []
/-- The lock of the module is released. -/
def AfterForkIs (a : Unit) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "_.release()" [W.glob "_lock"]; gives ()
theorem afterFork_only : Only (fun a s R => AfterForkIs W a s (Ret R) (Err R)) (afterFork W) := by same AfterForkIs afterFork []
/-- Nothing: None, for each argument, which is not looked at. The body is constant. -/
def NothingIs {A : Type} (a : A) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := gives ()
theorem noFork_only : Only (fun a s R => NothingIs a s (Ret R) (Err R)) (noFork : O → M U O Unit) := by same NothingIs noFork []
/-- With the lock of the module, the handler is put into the weak set of those that get a new lock in a child process. -/
def RegisterForkIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Locked W h s k fun s k h => then! W.call "_.add(_)" [W.glob "_at_fork_reinit_lock_weakset", a]; gives ()
theorem registerFork_only : Only (fun a s R => RegisterForkIs W a s (Ret R) (Err R)) (registerFork W) := by same RegisterForkIs registerFork []
/-- Each handler of the weak set makes its lock new, then the lock of the module is made new; after an exception of a handler the rest does not happen. -/
def ChildForkIs (n : Nat) (a : Unit) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Over W h n (W.glob "_at_fork_reinit_lock_weakset") () (fun _ x s k => then! W.call "_._at_fork_reinit()" [x]; gives ()) s fun _ s => then! W.call "_._at_fork_reinit()" [W.glob "_lock"]; gives ()
theorem childFork_only (n : Nat) : Only (fun a s R => ChildForkIs W n a s (Ret R) (Err R)) (childFork W n) := by same ChildForkIs childFork []

/-! ### Records -/

/-- The one argument itself, in place of the tuple, if the arguments are true, exactly one, a mapping, and that is true; it is looked up anew each time. Else the arguments. -/
def OneMapIs (h : O → U → Prop) (args : O) (s : U) (k : O → U → Prop) : Prop :=
  after b := W.truth args; if b = true then
    after n := W.num "len(_)" [args]; if (n == 1) = true then
      after x := W.call "_[_]" [args, W.int 0]; after b := W.test "isinstance(_, collections.abc.Mapping)" [x]; if b = true then
        after x := W.call "_[_]" [args, W.int 0]; after b := W.truth x; if b = true then Go h (W.call "_[_]" [args, W.int 0]) s k else gives args
      else gives args
    else gives args
  else gives args
theorem oneMap_is {h : O → U → Prop} {args : O} {s : U} {k : O → U → Prop} : Tries (oneMap W args s) k h ↔ OneMapIs W h args s k := by
  unfold oneMap OneMapIs; push [andM, Bool.false_eq_true, ite_false]
/-- `filename` is the last part of the path and `module` that without its extension. A TypeError, ValueError or AttributeError of any of these steps gives the path itself and `Unknown module`. -/
def RecFileIs (h : O → U → Prop) (self path : O) (s : U) (k : U → Prop) : Prop :=
  let bad := ExcAny W ["TypeError", "ValueError", "AttributeError"] (fun _ s => put "filename" self path; put "module" self (W.s "Unknown module"); k s) h
  Go bad (W.call "os.path.basename(_)" [path]) s fun f s => Go bad (W.setattr "filename" self f) s fun _ s => Go bad (W.attr "filename" self) s fun f s =>
  Go bad (W.call "os.path.splitext(_)" [f]) s fun p s => Go bad (W.call "_[_]" [p, W.int 0]) s fun m s => Go bad (W.setattr "module" self m) s fun _ s => k s
theorem recFile_is {h : O → U → Prop} {self path : O} {s : U} {k : Unit → U → Prop} : Tries (recFile W self path s) k h ↔ RecFileIs W h self path s (k ()) := by
  unfold recFile RecFileIs; push []
/-- `created` is `ct / 1e9`; `msecs` is `(ct % 1000000000) // 1000000 + 0.0`, but 0.0 if it is 999.0 and the whole seconds of `created` are not those of `ct`; `relativeCreated` is `(ct - _startTime) / 1e6`. -/
def RecTimeIs (h : O → U → Prop) (self ct : O) (s : U) (k : U → Prop) : Prop :=
  let rest (s : U) : Prop := after d := W.call "_ - _" [ct, W.glob "_startTime"]; after d := W.call "_ / _" [d, W.glob "1e6"]; put "relativeCreated" self d; k s
  after c := W.call "_ / _" [ct, W.glob "1e9"]; put "created" self c;
  after m := W.call "_ % _" [ct, W.int 1000000000]; after m := W.call "_ // _" [m, W.int 1000000]; after m := W.call "_ + _" [m, W.glob "0.0"]; put "msecs" self m;
  after m := W.attr "msecs" self; after b := W.test "_ == _" [m, W.glob "999.0"];
  if b = true then
    after c := W.attr "created" self; after i := W.call "int(_)" [c]; after j := W.call "_ // _" [ct, W.int 1000000000]; after b := W.test "_ != _" [i, j];
    if b = true then (put "msecs" self (W.glob "0.0"); rest s) else rest s
  else rest s
theorem recTime_is {h : O → U → Prop} {self ct : O} {s : U} {k : Unit → U → Prop} : Tries (recTime W self ct s) k h ↔ RecTimeIs W h self ct s (k ()) := by
  unfold recTime RecTimeIs; push [andM, Bool.false_eq_true, ite_false]
/-- With `logThreads` the number and the name of the thread, else None for both -/
def RecThreadIs (h : O → U → Prop) (self : O) (s : U) (k : U → Prop) : Prop :=
  now? b := "logThreads"; if b = true then
    after i := W.call "threading.get_ident()" []; put "thread" self i; after t := W.call "threading.current_thread()" []; after n := W.attr "name" t; put "threadName" self n; k s
  else put "thread" self W.none; put "threadName" self W.none; k s
theorem recThread_is {h : O → U → Prop} {self : O} {s : U} {k : Unit → U → Prop} : Tries (recThread W self s) k h ↔ RecThreadIs W h self s (k ()) := by
  unfold recThread RecThreadIs; push [nowIs, now]
/-- `processName` is None without `logMultiprocessing`; else `MainProcess`, and then the name of the current process if multiprocessing is imported, where an Exception leaves what is there. `process` is the number of the process with
`logProcesses` and a system that has it, else None. -/
def RecProcessIs (h : O → U → Prop) (self : O) (s : U) (k : U → Prop) : Prop :=
  let pid (s : U) : Prop := now? b := "logProcesses"; if b = true then (after b := W.test "hasattr(os, 'getpid')" []; if b = true then (after p := W.call "os.getpid()" []; put "process" self p; k s) else put "process" self W.none; k s)
    else put "process" self W.none; k s
  now? b := "logMultiprocessing"; if b = false then put "processName" self W.none; pid s else
  put "processName" self (W.s "MainProcess"); after mp := W.call "sys.modules.get(_)" [W.s "multiprocessing"];
  if W.isNone mp = false then
    let pass := Exc W "Exception" (fun _ s => pid s) h
    Go pass (W.call "_.current_process()" [mp]) s fun p s => Go pass (W.attr "name" p) s fun n s => Go pass (W.setattr "processName" self n) s fun _ s => pid s
  else pid s
theorem recProcess_is {h : O → U → Prop} {self : O} {s : U} {k : Unit → U → Prop} : Tries (recProcess W self s) k h ↔ RecProcessIs W h self s (k ()) := by
  unfold recProcess RecProcessIs; push [nowIs, now, andM, Bool.false_eq_true, ite_false]
/-- `taskName` is None; with `logAsyncioTasks` and asyncio imported it is the name of the current task, where an Exception leaves what is there. -/
def RecTaskIs (h : O → U → Prop) (self : O) (s : U) (k : U → Prop) : Prop :=
  put "taskName" self W.none; now? b := "logAsyncioTasks"; if b = true then
    after a := W.call "sys.modules.get(_)" [W.s "asyncio"]; after b := W.truth a; if b = true then
      let pass := Exc W "Exception" (fun _ s => k s) h
      Go pass (W.call "_.current_task()" [a]) s fun t s => Go pass (W.call "_.get_name()" [t]) s fun n s => Go pass (W.setattr "taskName" self n) s fun _ s => k s
    else k s
  else k s
theorem recTask_is {h : O → U → Prop} {self : O} {s : U} {k : Unit → U → Prop} : Tries (recTask W self s) k h ↔ RecTaskIs W h self s (k ()) := by
  unfold recTask RecTaskIs; push [nowIs, now]
/-- The time is asked for first. Then the attributes are set in this order: the arguments of the call as they are, but for `args` (a single true mapping takes the place of the tuple), `levelname` by `getLevelName`, `filename` and `module` from the
path, `exc_text` None; `func` and `sinfo` are None if they are left out; then the times, the thread, the process and the task. -/
def RecordInitIs (a : O × RecArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, a) := a
  after ct := W.call "time.time_ns()" []; put "name" self a.name; put "msg" self a.msg; OneMapIs W h a.args s fun x s => put "args" self x;
  after l := W.call "getLevelName(_)" [a.level]; put "levelname" self l; put "levelno" self a.level; put "pathname" self a.pathname;
  RecFileIs W h self a.pathname s fun s => put "exc_info" self a.excInfo; put "exc_text" self W.none; put "stack_info" self (a.sinfo.getD W.none); put "lineno" self a.lineno; put "funcName" self (a.func.getD W.none);
  RecTimeIs W h self ct s fun s => RecThreadIs W h self s fun s => RecProcessIs W h self s fun s => RecTaskIs W h self s fun s => gives ()
theorem recordInit_only : Only (fun a s R => RecordInitIs W a s (Ret R) (Err R)) (recordInit W) := by
  same RecordInitIs recordInit [oneMap_is, recFile_is, recTime_is, recThread_is, recProcess_is, recTask_is]
/-- `<LogRecord: name, levelno, pathname, lineno, "msg">`, the text of each asked for before the next is looked up. The message is the one without its arguments. -/
def RecordReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after x := W.attr "name" a; after n := W.text x; after x := W.attr "levelno" a; after l := W.text x; after x := W.attr "pathname" a; after p := W.text x; after x := W.attr "lineno" a; after i := W.text x;
  after x := W.attr "msg" a; after m := W.text x; gives (W.str (cs "<LogRecord: " ++ n ++ cs ", " ++ l ++ cs ", " ++ p ++ cs ", " ++ i ++ cs ", \"" ++ m ++ cs "\">"))
theorem recordRepr_only : Only (fun a s R => RecordReprIs W a s (Ret R) (Err R)) (recordRepr W) := by same RecordReprIs recordRepr []
/-- The `str` of the message, and with true arguments that `% args`; false arguments leave it as it is, `%` signs included. -/
def GetMessageIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after m := W.attr "msg" a; after m := W.call "str(_)" [m]; after x := W.attr "args" a; after b := W.truth x; if b = true then after x := W.attr "args" a; Go h (W.call "_ % _" [m, x]) s k else gives m
theorem getMessage_only : Only (fun a s R => GetMessageIs W a s (Ret R) (Err R)) (getMessage W) := by same GetMessageIs getMessage []
/-- The name of the module becomes the argument itself, which is not looked at. -/
def SetGlobalIs (n : String) (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call n [a]; gives ()
theorem setGlobal_only (n : String) : Only (fun a s R => SetGlobalIs W n a s (Ret R) (Err R)) (setGlobal W n) := by same SetGlobalIs setGlobal []
/-- What the name of the module is now -/
def GetGlobalIs (n : String) (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call n []) s k
theorem getGlobal_only (n : String) : Only (fun a s R => GetGlobalIs W n a s (Ret R) (Err R)) (getGlobal W n) := by same GetGlobalIs getGlobal []
/-- What the record factory of now makes of `None, None, '', 0, '', (), None, None`, with the dict put into its attributes -/
def MakeLogRecordIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after f := W.call "_logRecordFactory" []; after r := W.call "_(_, _, _, _, _, _, _, _)" [f, W.none, W.none, W.s "", W.int 0, W.s "", W.tup [], W.none, W.none];
  after d := W.attr "__dict__" r; then! W.call "_.update(_)" [d, a]; gives r
theorem makeLogRecord_only : Only (fun a s R => MakeLogRecordIs W a s (Ret R) (Err R)) (makeLogRecord W) := by same MakeLogRecordIs makeLogRecord []

/-! ### Styles -/

/-- `_fmt` is the format if it is true, else the default of the class; then the defaults, None if they are left out. -/
def PercentInitIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, f, d) := a
  OrElse W h f s (fun f s => put "_fmt" self f; put "_defaults" self (d.getD W.none); gives ()) fun s k => Go h (W.attr "default_format" self) s k
theorem percentInit_only : Only (fun a s R => PercentInitIs W a s (Ret R) (Err R)) (percentInit W) := by same PercentInitIs percentInit []
/-- True if `find` gives a place, from 0 on, for `asctime_search` in the format -/
def PercentTimeIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after f := W.attr "_fmt" a; after x := W.attr "asctime_search" a; after i := W.num "_.find(_)" [f, x]; gives (W.bool (decide (0 ≤ i)))
theorem percentTime_only : Only (fun a s R => PercentTimeIs W a s (Ret R) (Err R)) (percentTime W) := by same PercentTimeIs percentTime []
/-- None if the pattern is found somewhere in the format, else ValueError with the format and the first character of the default format. The rest of the format is not looked at. -/
def PercentValidateIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.attr "validation_pattern" a; after f := W.attr "_fmt" a; ask b := "_.search(_)" [p, f]; if b = false then
    after f := W.attr "_fmt" a; after f := W.text f; after d := W.attr "default_format" a; after c := W.call "_[_]" [d, W.int 0]; after c := W.text c;
    raises "ValueError" (cs "Invalid format '" ++ f ++ cs "' for '" ++ c ++ cs "' style")
  else gives ()
theorem percentValidate_only : Only (fun a s R => PercentValidateIs W a s (Ret R) (Err R)) (percentValidate W) := by same PercentValidateIs percentValidate []
/-- The attributes of the record; if there are true defaults, `defaults | attributes`, so an attribute goes before a default -/
def ValuesAre (h : O → U → Prop) (self record : O) (s : U) (k : O → U → Prop) : Prop :=
  after d := W.attr "_defaults" self; after b := W.truth d; if b = true then after r := W.attr "__dict__" record; Go h (W.call "_ | _" [d, r]) s k else Go h (W.attr "__dict__" record) s k
theorem styleValues_is {h : O → U → Prop} {self record : O} {s : U} {k : O → U → Prop} : Tries (styleValues W self record s) k h ↔ ValuesAre W h self record s k := by
  unfold styleValues ValuesAre; push []
/-- The format of the attribute `n` applied to the values by the operation `op` -/
def StyleFormatIs (n op : String) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := ValuesAre W h a.1 a.2 s fun v s => after f := W.attr n a.1; Go h (W.call op [f, v]) s k
theorem percentFormat__only : Only (fun a s R => StyleFormatIs W "_fmt" "_ % _" a s (Ret R) (Err R)) (percentFormat_ W) := by same StyleFormatIs percentFormat_ [styleValues_is]
theorem braceFormat__only : Only (fun a s R => StyleFormatIs W "_fmt" "_.format(**_)" a s (Ret R) (Err R)) (braceFormat_ W) := by same StyleFormatIs braceFormat_ [styleValues_is]
theorem dollarFormat__only : Only (fun a s R => StyleFormatIs W "_tpl" "_.substitute(**_)" a s (Ret R) (Err R)) (dollarFormat_ W) := by same StyleFormatIs dollarFormat_ [styleValues_is]
/-- What `_format` gives; only a KeyError becomes ValueError, with its text. -/
def PercentFormatIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go (Exc W "KeyError" (fun e s => RaiseF W h "ValueError" "Formatting field not found in record: %s" e s) h) (W.call "_._format(_)" [a.1, a.2]) s k
theorem percentFormat_only : Only (fun a s R => PercentFormatIs W a s (Ret R) (Err R)) (percentFormat W) := by same PercentFormatIs percentFormat [RaiseF]
/-- One replacement field. A true name has to match `field_spec`; then a true conversion has to be in `rsa`; then a true format has to match `fmt_spec`; each failure is a ValueError with the repr. After it a name was seen if there was one before,
or if this one is true. -/
def BracePartIs (h : O → U → Prop) (self : O) (b : Bool) (x : O) (s : U) (k : Bool → U → Prop) : Prop :=
  Go h (W.items x) s fun l s => match l with
  | [_, name, spec, conv] =>
    let last (b : Bool) (s : U) : Prop := after t := W.truth spec; if t = true then (after p := W.attr "fmt_spec" self; ask t := "_.match(_)" [p, spec]; if (!t) = true then RaiseF W h "ValueError" "bad specifier: %r" spec s else gives b) else gives b
    let rest (b : Bool) (s : U) : Prop := after t := W.truth conv; if t = true then (after t := W.test "_ in _" [conv, W.s "rsa"]; if (!t) = true then RaiseF W h "ValueError" "invalid conversion: %r" conv s else last b s) else last b s
    after t := W.truth name; if t = true then (after p := W.attr "field_spec" self; ask t := "_.match(_)" [p, name]; if t = false then RaiseF W h "ValueError" "invalid field name/expression: %r" name s else rest true s) else rest b s
  | _ => h W.out s
theorem bracePart_is {h : O → U → Prop} {self x : O} {b : Bool} {s : U} {k : Bool → U → Prop} : Tries (bracePart W self b x s) k h ↔ BracePartIs W h self b x s k := by
  unfold bracePart BracePartIs; push []; nx
  rename_i l s; rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> push [andM, failF, fmt, RaiseF, Bool.false_eq_true, ite_false]
/-- Each part that the parser of string.Formatter gives is checked, in order. A ValueError, also one of the parser, becomes ValueError `invalid format: ` with its text; then ValueError if no part had a name. -/
def BraceValidateIs (n : Nat) (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let bad := Exc W "ValueError" (fun e s => RaiseF W h "ValueError" "invalid format: %s" e s) h
  Go bad (W.attr "_fmt" a) s fun f s => Go bad (W.call "_.parse(_)" [W.glob "_str_formatter", f]) s fun l s => Over W bad n l false (BracePartIs W bad a) s fun (b : Bool) s =>
  if b = false then raises "ValueError" (cs "invalid format: no fields") else gives ()
theorem braceValidate_only (n : Nat) : Only (fun a s R => BraceValidateIs W n a s (Ret R) (Err R)) (braceValidate W n) := by
  same BraceValidateIs braceValidate [bracePart_is, RaiseF, Bool.false_eq_true]
/-- First what the class above does with the same arguments, then a Template of `_fmt` in `_tpl` -/
def DollarInitIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "super().__init__(*_, **_)" [a.2.1, a.2.2]; after f := W.attr "_fmt" a.1; after t := W.call "Template(_)" [f]; put "_tpl" a.1 t; gives ()
theorem dollarInit_only : Only (fun a s R => DollarInitIs W a s (Ret R) (Err R)) (dollarInit W) := by same DollarInitIs dollarInit []
/-- True if `$asctime` or `asctime_search` is found in the format; the second is looked for only without the first. -/
def DollarTimeIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after f := W.attr "_fmt" a; after i := W.num "_.find(_)" [f, W.s "$asctime"]; if 0 ≤ i then gives (W.bool true) else
  after x := W.attr "asctime_search" a; after i := W.num "_.find(_)" [f, x]; gives (W.bool (decide (0 ≤ i)))
theorem dollarTime_only : Only (fun a s R => DollarTimeIs W a s (Ret R) (Err R)) (dollarTime W) := by same DollarTimeIs dollarTime []
/-- One match: a name, or a name in braces, is a field; a match that is `$` alone is ValueError; any other (`$$`) is passed over. -/
def DollarPartIs (h : O → U → Prop) (b : Bool) (m : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after d := W.call "_.groupdict()" [m]; ask t := "_[_]" [d, W.s "named"]; if t = true then (then! W.call "_[_]" [d, W.s "named"]; gives true) else
  ask t := "_[_]" [d, W.s "braced"]; if t = true then (then! W.call "_[_]" [d, W.s "braced"]; gives true) else
  after g := W.call "_.group(_)" [m, W.int 0]; after t := W.test "_ == _" [g, W.s "$"]; if t = true then raises "ValueError" (cs "invalid format: bare '$' not allowed") else gives b
theorem dollarPart_is {h : O → U → Prop} {m : O} {b : Bool} {s : U} {k : Bool → U → Prop} : Tries (dollarPart W b m s) k h ↔ DollarPartIs W h b m s k := by unfold dollarPart DollarPartIs; push []
/-- Each match of the pattern of Template in the format is checked, in order; then ValueError if none was a field. -/
def DollarValidateIs (n : Nat) (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.call "Template.pattern" []; after f := W.attr "_fmt" a; after l := W.call "_.finditer(_)" [p, f]; Over W h n l false (DollarPartIs W h) s fun (b : Bool) s =>
  if b = false then raises "ValueError" (cs "invalid format: no fields") else gives ()
theorem dollarValidate_only (n : Nat) : Only (fun a s R => DollarValidateIs W n a s (Ret R) (Err R)) (dollarValidate W n) := by same DollarValidateIs dollarValidate [dollarPart_is]

/-! ### Formatters -/

abbrev BadStyleIs (h : O → U → Prop) (s : U) : Prop := after l := W.call "_.keys()" [W.glob "_STYLES"]; after t := W.call "_.join(_)" [W.s ",", l]; RaiseF W h "ValueError" "Style must be one of: %s" t s
/-- ValueError with the known styles for a style (`%` if none is given) that is not one of them. `_style` is the style object, made of the format and the defaults; it is checked by its `validate` unless `validate` is false; then `_fmt` is the format
of the style and `datefmt` the argument. -/
def FormatterInitIs (a : O × FmtArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, a) := a
  let style := a.style.getD (W.s "%")
  let rest (s : U) : Prop := after t := W.attr "_style" self; after f := W.attr "_fmt" t; put "_fmt" self f; put "datefmt" self (a.datefmt.getD W.none); gives ()
  after b := W.test "_ in _" [style, W.glob "_STYLES"]; if b = false then BadStyleIs W h s else
  after p := W.call "_[_]" [W.glob "_STYLES", style]; after c := W.call "_[_]" [p, W.int 0]; after t := W.call "_(_, defaults=_)" [c, a.fmt.getD W.none, a.defaults.getD W.none]; put "_style" self t;
  after b := W.truth (a.validate.getD (W.bool true)); if b = true then (after t := W.attr "_style" self; then! W.call "_.validate()" [t]; rest s) else rest s
theorem formatterInit_only : Only (fun a s R => FormatterInitIs W a s (Ret R) (Err R)) (formatterInit W) := by same FormatterInitIs formatterInit [badStyle, RaiseF]
/-- `<ClassName (text)>` with the text of the attribute `n` -/
def ReprOfIs (n : String) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ClassName W h a s fun c s => after c := W.text c; after f := W.attr n a; after f := W.text f; gives (W.str (cs "<" ++ c ++ cs " (" ++ f ++ cs ")>"))
theorem reprOf_only (n : String) : Only (fun a s R => ReprOfIs W n a s (Ret R) (Err R)) (reprOf W n) := by same ReprOfIs reprOf []
/-- The time of the record goes through `converter`. A true `datefmt` is given to `strftime`, and that is all; else `default_time_format` is, and if `default_msec_format` is true, it `%` the pair of that text and `msecs`. -/
def FormatTimeIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, record, f) := a
  after c := W.attr "created" record; after ct := W.call "_.converter(_)" [self, c]; after b := W.truth (f.getD W.none); if b = true then Go h (W.call "time.strftime(_, _)" [f.getD W.none, ct]) s k else
  after d := W.attr "default_time_format" self; after t := W.call "time.strftime(_, _)" [d, ct]; after m := W.attr "default_msec_format" self; after b := W.truth m;
  if b = true then after m := W.attr "default_msec_format" self; after x := W.attr "msecs" record; Go h (W.call "_ % _" [m, W.tup [t, x]]) s k else gives t
theorem formatTime_only : Only (fun a s R => FormatTimeIs W a s (Ret R) (Err R)) (formatTime W) := by same FormatTimeIs formatTime []
/-- What `traceback.print_exception` writes for the three items, without limit, less one newline at its end. The buffer is closed, but not after an exception. `self` is not looked at. -/
def FormatExceptionIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let ei := a.2
  after sio := W.call "io.StringIO()" []; after tb := W.call "_[_]" [ei, W.int 2]; after t := W.call "_[_]" [ei, W.int 0]; after v := W.call "_[_]" [ei, W.int 1];
  then! W.call "traceback.print_exception(_, _, _, limit=_, file=_)" [t, v, tb, W.none, sio]; after x := W.call "_.getvalue()" [sio]; then! W.call "_.close()" [sio];
  after e := W.call "_[_:]" [x, W.int (-1)]; after b := W.test "_ == _" [e, W.s "\n"]; if b = true then Go h (W.call "_[:_]" [x, W.int (-1)]) s k else gives x
theorem formatException_only : Only (fun a s R => FormatExceptionIs W a s (Ret R) (Err R)) (formatException W) := by same FormatExceptionIs formatException []
/-- What `usesTime` of the style gives -/
def UsesTimeIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after t := W.attr "_style" a; Go h (W.call "_.usesTime()" [t]) s k
theorem usesTime_only : Only (fun a s R => UsesTimeIs W a s (Ret R) (Err R)) (usesTime W) := by same UsesTimeIs usesTime []
/-- What `format` of the style gives for the record -/
def FormatMessageIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after t := W.attr "_style" a.1; Go h (W.call "_.format(_)" [t, a.2]) s k
theorem formatMessage_only : Only (fun a s R => FormatMessageIs W a s (Ret R) (Err R)) (formatMessage W) := by same FormatMessageIs formatMessage []
/-- The argument itself; the body is constant. -/
def FormatStackIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := gives a.2
theorem formatStack_only : Only (fun a s R => FormatStackIs a s (Ret R) (Err R)) (formatStack : O × O → M U O O) := by same FormatStackIs formatStack []
/-- The text with a newline after it, unless its last character is one; an empty text gets one. -/
def EndLineIs (h : O → U → Prop) (t : O) (s : U) (k : O → U → Prop) : Prop := after e := W.call "_[_:]" [t, W.int (-1)]; after b := W.test "_ != _" [e, W.s "\n"]; if b = true then Go h (W.call "_ + _" [t, W.s "\n"]) s k else gives t
theorem endLine_is {h : O → U → Prop} {t : O} {s : U} {k : O → U → Prop} : Tries (endLine W t s) k h ↔ EndLineIs W h t s k := by unfold endLine EndLineIs; push []
/-- `message` becomes what `getMessage` gives, and `asctime` the formatted time if the format uses it. Then the text of `formatMessage`. With true `exc_info` and no true `exc_text`, `exc_text` becomes the formatted exception, and stays in the record;
a true `exc_text` comes after the text on a line of its own, also if there is no `exc_info`; so does a true `stack_info`, through `formatStack`. -/
def FormatIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, r) := a
  let stack (t : O) (s : U) : Prop := after i := W.attr "stack_info" r; after b := W.truth i; if b = true then EndLineIs W h t s fun t s => after i := W.attr "stack_info" r; after x := W.call "_.formatStack(_)" [self, i]; Go h (W.call "_ + _" [t, x]) s k
    else gives t
  let trace (t : O) (s : U) : Prop := after e := W.attr "exc_text" r; after b := W.truth e; if b = true then EndLineIs W h t s fun t s => after e := W.attr "exc_text" r; Go h (W.call "_ + _" [t, e]) s stack else stack t s
  let main (s : U) : Prop := after t := W.call "_.formatMessage(_)" [self, r]; after e := W.attr "exc_info" r; after b := W.truth e; if b = true then
      after e := W.attr "exc_text" r; after b := W.truth e; if b = false then (after e := W.attr "exc_info" r; after x := W.call "_.formatException(_)" [self, e]; put "exc_text" r x; trace t s) else trace t s
    else trace t s
  after m := W.call "_.getMessage()" [r]; put "message" r m; ask b := "_.usesTime()" [self];
  if b = true then (after d := W.attr "datefmt" self; after x := W.call "_.formatTime(_, _)" [self, r, d]; put "asctime" r x; main s) else main s
theorem format_only : Only (fun a s R => FormatIs W a s (Ret R) (Err R)) (format W) := by same FormatIs format [endLine_is]
/-- `linefmt` is the formatter if it is true, else the default formatter of the module. -/
def BuffInitIs (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.truth (a.2.getD W.none); if b = true then Go h (W.setattr "linefmt" a.1 (a.2.getD W.none)) s k else Go h (W.setattr "linefmt" a.1 (W.glob "_defaultFormatter")) s k
theorem buffInit_only : Only (fun a s R => BuffInitIs W a s (Ret R) (Err R)) (buffInit W) := by same BuffInitIs buffInit []
/-- The empty text for all records, which are not looked at; the body is constant. -/
def NoTextIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := gives (W.s "")
theorem noText_only : Only (fun a s R => NoTextIs W a s (Ret R) (Err R)) (noText W) := by same NoTextIs noText []
/-- The empty text for no records. Else the header, what `linefmt` gives for each record, in order, and the footer, one after the other with `+`. -/
def BuffFormatIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, l) := a
  after m := W.num "len(_)" [l]; if 0 < m then
    after x := W.call "_.formatHeader(_)" [self, l]; after r := W.call "_ + _" [W.s "", x];
    Over W h n l r (fun r x s k => after f := W.attr "linefmt" self; after x := W.call "_.format(_)" [f, x]; Go h (W.call "_ + _" [r, x]) s k) s fun r s =>
    after x := W.call "_.formatFooter(_)" [self, l]; Go h (W.call "_ + _" [r, x]) s k
  else gives (W.s "")
theorem buffFormat_only (n : Nat) : Only (fun a s R => BuffFormatIs W n a s (Ret R) (Err R)) (buffFormat W n) := by same BuffFormatIs buffFormat []
end
end PyLean.TextLibs.Lg
