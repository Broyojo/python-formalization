import PyLean.TextLibs.Lh.Files

/-! What the handlers for files of Lib/logging/handlers.py do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Lh

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg
open PyLean.TextLibs.Op (fmt join RaiseF Over)
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries cs tries_congr)

section
variable {U O : Type} (W : World U O)

/-- What `logging.FileHandler` does at its start gets the file name, the mode, the encoding, `delay` and `errors`; after it `mode`, `encoding` and `errors` of the handler are the arguments again, so the encoding is the one that was given. -/
def RotBaseInitIs (a : O × RotArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, a) := a
  then! W.call "logging.FileHandler.__init__(_, _, mode=_, encoding=_, delay=_, errors=_)" [self, a.filename, a.mode, a.encoding.getD W.none, a.delay.getD (W.bool false), a.errors.getD W.none];
  put "mode" self a.mode; put "encoding" self (a.encoding.getD W.none); put "errors" self (a.errors.getD W.none); gives ()
theorem rotBaseInit_only : Only (fun a s R => RotBaseInitIs W a s (Ret R) (Err R)) (rotBaseInit W) := by same RotBaseInitIs rotBaseInit []
/-- `shouldRollover` is asked with the record; if it says yes, `doRollover` is called; then the record is written as `logging.FileHandler` does. An Exception of any of these goes to `handleError` with the record; so after a failed rollover the record is not written.
An exception that is no Exception goes on. -/
def RotBaseEmitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, r) := a
  let bad := Exc W "Exception" (fun _ s => then! W.call "_.handleError(_)" [self, r]; gives ()) h
  let write (s : U) : Prop := Go bad (W.call "logging.FileHandler.emit(_, _)" [self, r]) s fun _ s => gives ()
  Go bad (W.call "_.shouldRollover(_)" [self, r]) s fun b s => Go bad (W.truth b) s fun b s => if b = true then Go bad (W.call "_.doRollover()" [self]) s fun _ s => write s else write s
theorem rotBaseEmit_only : Only (fun a s R => RotBaseEmitIs W a s (Ret R) (Err R)) (rotBaseEmit W) := by same RotBaseEmitIs rotBaseEmit []
/-- The name itself if `namer` cannot be called, else what `namer`, looked up again, gives for the name -/
def RotationFilenameIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after g := W.attr "namer" a.1; after b := W.test "callable(_)" [g]; if b = false then gives a.2 else after g := W.attr "namer" a.1; Go h (W.call "_(_)" [g, a.2]) s k
theorem rotationFilename_only : Only (fun a s R => RotationFilenameIs W a s (Ret R) (Err R)) (rotationFilename W) := by same RotationFilenameIs rotationFilename []
/-- If `rotator` cannot be called: the source is renamed to the destination if there is something at the source, and nothing happens if there is not. Else `rotator`, looked up again, is called with the two; whether the source is there is not asked then. -/
def RotateIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, src, dst) := a
  after g := W.attr "rotator" self; after b := W.test "callable(_)" [g]; if b = false then
    ask b := "os.path.exists(_)" [src]; if b = true then (then! W.call "os.rename(_, _)" [src, dst]; gives ()) else gives ()
  else after g := W.attr "rotator" self; then! W.call "_(_, _)" [g, src, dst]; gives ()
theorem rotate_only : Only (fun a s R => RotateIs W a s (Ret R) (Err R)) (rotate W) := by same RotateIs rotate []

/-! ### RotatingFileHandler -/

/-- For a mode without `b` the encoding goes through `io.text_encoding`. -/
def TextEncodingIs (h : O → U → Prop) (mode encoding : O) (s : U) (k : O → U → Prop) : Prop :=
  after b := W.test "_ in _" [W.s "b", mode]; if b = false then Go h (W.call "io.text_encoding(_)" [encoding]) s k else gives encoding
theorem textEncoding_is {h : O → U → Prop} {m e : O} {s : U} {k : O → U → Prop} : Tries (textEncoding W m e s) k h ↔ TextEncodingIs W h m e s k := by unfold textEncoding TextEncodingIs; push []
/-- With `maxBytes` over 0 the mode is `a`, whatever was given; else it is the one that was given, `a` if none was. What BaseRotatingHandler does at its start gets the rest; then `maxBytes` and `backupCount` (0 for each that is left out) are set. -/
def SizeInitIs (a : O × SizeArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, a) := a
  after b := W.test "_ > _" [a.maxBytes.getD (W.int 0), W.int 0];
  let mode := if b = true then W.s "a" else a.mode.getD (W.s "a")
  TextEncodingIs W h mode (a.encoding.getD W.none) s fun e s =>
  then! W.call "BaseRotatingHandler.__init__(_, _, _, encoding=_, delay=_, errors=_)" [self, a.filename, mode, e, a.delay.getD (W.bool false), a.errors.getD W.none];
  put "maxBytes" self (a.maxBytes.getD (W.int 0)); put "backupCount" self (a.backupCount.getD (W.int 0)); gives ()
theorem sizeInit_only : Only (fun a s R => SizeInitIs W a s (Ret R) (Err R)) (sizeInit W) := by same SizeInitIs sizeInit [textEncoding_is]
/-- A true stream is closed, and then the handler has none. After an exception of the closing it still has it. -/
def CloseStreamIs (h : O → U → Prop) (self : O) (s : U) (k : U → Prop) : Prop :=
  after t := W.attr "stream" self; after b := W.truth t; if b = true then (after t := W.attr "stream" self; then! W.call "_.close()" [t]; put "stream" self W.none; k s) else k s
theorem closeStream_is {h : O → U → Prop} {self : O} {s : U} {k : Unit → U → Prop} : Tries (closeStream W self s) k h ↔ CloseStreamIs W h self s (k ()) := by unfold closeStream CloseStreamIs; push []
/-- Without a true `delay` the file is opened by `_open`, and that is the stream. -/
def OpenStreamIs (h : O → U → Prop) (self : O) (s : U) (k : U → Prop) : Prop :=
  after d := W.attr "delay" self; after b := W.truth d; if b = false then (after t := W.call "_._open()" [self]; put "stream" self t; k s) else k s
theorem openStream_is {h : O → U → Prop} {self : O} {s : U} {k : Unit → U → Prop} : Tries (openStream W self s) k h ↔ OpenStreamIs W h self s (k ()) := by unfold openStream OpenStreamIs; push []
/-- One number `i`: both names, `base.i` and `base.(i + 1)`, are made with `rotation_filename`. If the first file is there, the second is removed if it is there, and the first gets the name of the second. -/
def ShiftIs (h : O → U → Prop) (self i : O) (s : U) (k : U → Prop) : Prop :=
  after b := W.attr "baseFilename" self; after t := W.call "_ % _" [W.s "%s.%d", W.tup [b, i]]; after x := W.call "_.rotation_filename(_)" [self, t];
  after b := W.attr "baseFilename" self; after j := W.call "_ + _" [i, W.int 1]; after t := W.call "_ % _" [W.s "%s.%d", W.tup [b, j]]; after y := W.call "_.rotation_filename(_)" [self, t];
  let move (s : U) : Prop := then! W.call "os.rename(_, _)" [x, y]; k s
  ask b := "os.path.exists(_)" [x]; if b = true then (ask b := "os.path.exists(_)" [y]; if b = true then (then! W.call "os.remove(_)" [y]; move s) else move s) else k s
theorem shift_is {h : O → U → Prop} {self i : O} {s : U} {k : Unit → U → Prop} : Tries (shift W self i s) k h ↔ ShiftIs W h self i s (k ()) := by unfold shift ShiftIs numbered; push []
/-- The numbers of `range(backupCount - 1, 0, -1)`, one after the other; then the file with `.1`, if it is there, is removed, and `rotate` is called with the file of the handler and that name. -/
def BackupsIs (h : O → U → Prop) (n : Nat) (self : O) (s : U) (k : U → Prop) : Prop :=
  after c := W.attr "backupCount" self; after c := W.call "_ - _" [c, W.int 1]; after r := W.call "range(_, _, _)" [c, W.int 0, W.int (-1)];
  Over W h n r () (fun _ i s k => ShiftIs W h self i s (k ())) s fun _ s =>
  after b := W.attr "baseFilename" self; after t := W.call "_ + _" [b, W.s ".1"]; after y := W.call "_.rotation_filename(_)" [self, t];
  let last (s : U) : Prop := after b := W.attr "baseFilename" self; then! W.call "_.rotate(_, _)" [self, b, y]; k s
  ask b := "os.path.exists(_)" [y]; if b = true then (then! W.call "os.remove(_)" [y]; last s) else last s
theorem backups_is {h : O → U → Prop} {n : Nat} {self : O} {s : U} {k : Unit → U → Prop} : Tries (backups W n self s) k h ↔ BackupsIs W h n self s (k ()) := by unfold backups BackupsIs; push [Op.over_is, shift_is]
/-- The stream is closed. With `backupCount` over 0 the files get their new names, from the oldest to the newest, and the one after the last is removed; without backups no file is touched, so the handler goes on at the end of the same file, or empties it if the mode says so.
Then the file is opened. -/
def SizeRolloverIs (n : Nat) (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  CloseStreamIs W h a s fun s => after c := W.attr "backupCount" a; after b := W.test "_ > _" [c, W.int 0]; if b = true then BackupsIs W h n a s fun s => OpenStreamIs W h a s fun s => gives () else OpenStreamIs W h a s fun s => gives ()
theorem sizeRollover_only (n : Nat) : Only (fun a s R => SizeRolloverIs W n a s (Ret R) (Err R)) (sizeRollover W n) := by same SizeRolloverIs sizeRollover [closeStream_is, backups_is, openStream_is]
/-- Something is at the path of the handler, and it is not a regular file. -/
def NotRegularIs (h : O → U → Prop) (self : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after p := W.attr "baseFilename" self; ask b := "os.path.exists(_)" [p]; if b = true then after p := W.attr "baseFilename" self; ask b := "os.path.isfile(_)" [p]; gives (!b) else gives false
theorem notRegular_is {h : O → U → Prop} {self : O} {s : U} {k : Bool → U → Prop} : Tries (notRegular W self s) k h ↔ NotRegularIs W h self s k := by unfold notRegular NotRegularIs; push [Lg.andM]
/-- False for a stream that cannot tell its place (`io.UnsupportedOperation`), and at the place 0. Else the formatted record with one newline is measured by `len`, which counts characters: True if the place and that length come to `maxBytes` or more, and the path is not one of
something other than a regular file. -/
def SizeFullIs (h : O → U → Prop) (self r : O) (s : U) (k : O → U → Prop) : Prop :=
  let bad := Exc W "io.UnsupportedOperation" (fun _ s => gives (W.bool false)) h
  Go bad (W.attr "stream" self) s fun t s => Go bad (W.call "_.tell()" [t]) s fun p s =>
  after b := W.truth p; if b = false then gives (W.bool false) else
  after m := W.call "_.format(_)" [self, r]; after m := W.call "_ % _" [W.s "%s\n", m]; after n := W.num "len(_)" [m]; after e := W.call "_ + _" [p, W.int n]; after x := W.attr "maxBytes" self; after b := W.test "_ >= _" [e, x];
  if b = true then NotRegularIs W h self s fun b s => if b = true then gives (W.bool false) else gives (W.bool true) else gives (W.bool false)
theorem sizeFull_is {h : O → U → Prop} {self r : O} {s : U} {k : O → U → Prop} : Tries (sizeFull W self r s) k h ↔ SizeFullIs W h self r s k := by unfold sizeFull SizeFullIs; push [notRegular_is, Bool.false_eq_true, fmt]
/-- Without a stream the file is opened, and stays open. With `maxBytes` over 0 the place and the length of the record decide; else False. -/
def SizeShouldIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, r) := a
  let go (s : U) : Prop := after m := W.attr "maxBytes" self; after b := W.test "_ > _" [m, W.int 0]; if b = true then SizeFullIs W h self r s k else gives (W.bool false)
  after t := W.attr "stream" self; if W.isNone t = true then (after t := W.call "_._open()" [self]; put "stream" self t; go s) else go s
theorem sizeShould_only : Only (fun a s R => SizeShouldIs W a s (Ret R) (Err R)) (sizeShould W) := by same SizeShouldIs sizeShould [sizeFull_is]

/-! ### TimedRotatingFileHandler -/

/-- `when` is this text. -/
abbrev WhenIs (h : O → U → Prop) (self : O) (t : String) (s : U) (k : Bool → U → Prop) : Prop := Go h (W.attr "when" self) s fun w s => Go h (W.test "_ == _" [w, W.s t]) s k
/-- `when` begins with `W`. -/
abbrev WeeklyIs (h : O → U → Prop) (self : O) (s : U) (k : Bool → U → Prop) : Prop := Go h (W.attr "when" self) s fun w s => Asks W h "_.startswith(_)" [w, W.s "W"] s k
/-- The seconds of one interval, the format of the date in a name, and the pattern that finds it, with no digit before or after it -/
def PeriodIs (h : O → U → Prop) (self : O) (i : Int) (suffix pattern : String) (s : U) (k : O → U → Prop) : Prop :=
  put "interval" self (W.int i); put "suffix" self (W.s suffix); gives (W.str (cs "(?<!\\d)" ++ cs pattern ++ cs "(?!\\d)"))
theorem period_is {h : O → U → Prop} {self : O} {i : Int} {x p : String} {s : U} {k : O → U → Prop} : Tries (period W self i x p s) k h ↔ PeriodIs W h self i x p s k := by unfold period PeriodIs; push []
/-- A week: 604800 seconds; ValueError if `when` has not two characters, or if the second is less than `0` or more than `6`; that character as an int is `dayOfWeek`. -/
def WeekPeriodIs (h : O → U → Prop) (self : O) (s : U) (k : O → U → Prop) : Prop :=
  put "interval" self (W.int 604800); after w := W.attr "when" self; after n := W.num "len(_)" [w];
  if n ≠ 2 then after w := W.attr "when" self; RaiseF W h "ValueError" "You must specify a day for weekly rollover from 0 to 6 (0 is Monday): %s" w s else
  let bad (s : U) : Prop := after w := W.attr "when" self; RaiseF W h "ValueError" "Invalid day specified for weekly rollover: %s" w s
  after w := W.attr "when" self; after c := W.call "_[_]" [w, W.int 1]; after b := W.test "_ < _" [c, W.s "0"]; if b = true then bad s else
  after w := W.attr "when" self; after c := W.call "_[_]" [w, W.int 1]; after b := W.test "_ > _" [c, W.s "6"]; if b = true then bad s else
  after w := W.attr "when" self; after c := W.call "_[_]" [w, W.int 1]; after d := W.call "int(_)" [c]; put "dayOfWeek" self d; put "suffix" self (W.s "%Y-%m-%d"); gives (W.s "(?<!\\d)\\d{4}-\\d{2}-\\d{2}(?!\\d)")
theorem weekPeriod_is {h : O → U → Prop} {self : O} {s : U} {k : O → U → Prop} : Tries (weekPeriod W self s) k h ↔ WeekPeriodIs W h self s k := by unfold weekPeriod WeekPeriodIs dayChar; push [Lg.orM, failF, fmt, RaiseF, World.s, ite_true, Bool.false_eq_true, ite_false]
/-- S, M and H are 1, 60 and 3600 seconds with a name down to the second, the minute and the hour; D and MIDNIGHT are 86400 seconds, and W with a day is a week, with the date alone; any other text is ValueError. -/
def WhenPeriodIs (h : O → U → Prop) (self : O) (s : U) (k : O → U → Prop) : Prop :=
  WhenIs W h self "S" s fun b s => if b = true then PeriodIs W h self 1 "%Y-%m-%d_%H-%M-%S" "\\d{4}-\\d{2}-\\d{2}_\\d{2}-\\d{2}-\\d{2}" s k else
  WhenIs W h self "M" s fun b s => if b = true then PeriodIs W h self 60 "%Y-%m-%d_%H-%M" "\\d{4}-\\d{2}-\\d{2}_\\d{2}-\\d{2}" s k else
  WhenIs W h self "H" s fun b s => if b = true then PeriodIs W h self 3600 "%Y-%m-%d_%H" "\\d{4}-\\d{2}-\\d{2}_\\d{2}" s k else
  let day (s : U) : Prop := PeriodIs W h self 86400 "%Y-%m-%d" "\\d{4}-\\d{2}-\\d{2}" s k
  WhenIs W h self "D" s fun b s => if b = true then day s else WhenIs W h self "MIDNIGHT" s fun b s => if b = true then day s else
  WeeklyIs W h self s fun b s => if b = true then WeekPeriodIs W h self s k else after w := W.attr "when" self; RaiseF W h "ValueError" "Invalid rollover interval specified: %s" w s
theorem whenPeriod_is {h : O → U → Prop} {self : O} {s : U} {k : O → U → Prop} : Tries (whenPeriod W self s) k h ↔ WhenPeriodIs W h self s k := by unfold whenPeriod WhenPeriodIs whenIs weekly; push [Lg.orM, period_is, weekPeriod_is, failF, fmt, RaiseF, World.s, ite_true, Bool.false_eq_true, ite_false]
/-- What BaseRotatingHandler does at its start gets the mode `a`, always; so the file is open already when a `when` that is not known is ValueError. `when` in capitals, `backupCount`, `utc` and `atTime` are set; then the interval, the format and the pattern, which is compiled
for ASCII digits. The interval is multiplied by `interval`. The first rollover is computed from the time of the last change of the file if it is there, else from the time of now, as an int. -/
def TimedInitIs (a : O × TimeArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, a) := a
  after e := W.call "io.text_encoding(_)" [a.encoding.getD W.none];
  then! W.call "BaseRotatingHandler.__init__(_, _, _, encoding=_, delay=_, errors=_)" [self, a.filename, W.s "a", e, a.delay.getD (W.bool false), a.errors.getD W.none];
  after w := W.call "_.upper()" [a.when_.getD (W.s "h")]; put "when" self w; put "backupCount" self (a.backupCount.getD (W.int 0)); put "utc" self (a.utc.getD (W.bool false)); put "atTime" self (a.atTime.getD W.none);
  WhenPeriodIs W h self s fun x s => after x := W.call "re.compile(_, _)" [x, W.glob "re.ASCII"]; put "extMatch" self x;
  after i := W.attr "interval" self; after i := W.call "_ * _" [i, a.interval.getD (W.int 1)]; put "interval" self i; after f := W.attr "baseFilename" self;
  let first (t : O) (s : U) : Prop := after t := W.call "int(_)" [t]; after r := W.call "_.computeRollover(_)" [self, t]; put "rolloverAt" self r; gives ()
  ask b := "os.path.exists(_)" [f]; if b = true then after st := W.call "os.stat(_)" [f]; Go h (W.attr "st_mtime" st) s first else Go h (W.call "time.time()" []) s first
theorem timedInit_only : Only (fun a s R => TimedInitIs W a s (Ret R) (Err R)) (timedInit W) := by same TimedInitIs timedInit [whenPeriod_is]
/-- `(h * 60 + m) * 60 + s` -/
abbrev SecondsIs (h : O → U → Prop) (x y z : (O → U → Prop) → U → Prop) (s : U) (k : O → U → Prop) : Prop :=
  x (fun x s => after a := W.call "_ * _" [x, W.int 60]; y (fun y s => after b := W.call "_ + _" [a, y]; after c := W.call "_ * _" [b, W.int 60]; z (fun z s => Go h (W.call "_ + _" [c, z]) s k) s) s) s
/-- The time of day at which a file ends is 86400 seconds, or that of `atTime` down to the second. Less the time of day in `t` (its items 3, 4 and 5) this is `r`. If it is 0 or less, a day of 86400 seconds is added, and the day of the week (item 6 of `t`) is the next one. -/
def ToNextIs (h : O → U → Prop) (self t : O) (s : U) (k : O × O → U → Prop) : Prop :=
  after x := W.call "_[_]" [t, W.int 3]; after y := W.call "_[_]" [t, W.int 4]; after z := W.call "_[_]" [t, W.int 5]; after d := W.call "_[_]" [t, W.int 6];
  let part (n : String) (k : O → U → Prop) (s : U) : Prop := after a := W.attr "atTime" self; Go h (W.attr n a) s k
  let rest (ts : O) (s : U) : Prop := SecondsIs W h (fun k s => k x s) (fun k s => k y s) (fun k s => k z s) s fun u s => after r := W.call "_ - _" [ts, u];
    after b := W.test "_ <= _" [r, W.int 0]; if b = true then after r := W.call "_ += _" [r, W.int 86400]; after d := W.call "_ + _" [d, W.int 1]; after d := W.call "_ % _" [d, W.int 7]; gives (r, d) else gives (r, d)
  after a := W.attr "atTime" self; if W.isNone a = true then rest (W.int 86400) s else SecondsIs W h (part "hour") (part "minute") (part "second") s rest
theorem toNext_is {h : O → U → Prop} {self t : O} {s : U} {k : O × O → U → Prop} : Tries (toNext W self t s) k h ↔ ToNextIs W h self t s k := by unfold toNext ToNextIs seconds; push []
/-- For a day of the week that is not `dayOfWeek`: the days up to it are added, `dayOfWeek - day` if it is still to come in this week, else `6 - day + dayOfWeek + 1`. Then all of the interval but its first day (its first week for W) is added. -/
def AddDaysIs (h : O → U → Prop) (self d r : O) (s : U) (k : O → U → Prop) : Prop :=
  let rest (n : Int) (r : O) (s : U) : Prop := after i := W.attr "interval" self; after x := W.call "_ - _" [i, W.int n]; Go h (W.call "_ += _" [r, x]) s k
  let wait (w : O) (s : U) : Prop := after w := W.call "_ * _" [w, W.int 86400]; Go h (W.call "_ += _" [r, w]) s (rest 604800)
  WeeklyIs W h self s fun b s => if b = true then
    after e := W.attr "dayOfWeek" self; after b := W.test "_ != _" [d, e]; if b = true then
      after e := W.attr "dayOfWeek" self; after b := W.test "_ < _" [d, e]; if b = true then after e := W.attr "dayOfWeek" self; Go h (W.call "_ - _" [e, d]) s wait else
      after x := W.call "_ - _" [W.int 6, d]; after e := W.attr "dayOfWeek" self; after x := W.call "_ + _" [x, e]; Go h (W.call "_ + _" [x, W.int 1]) s wait
    else rest 604800 r s
  else rest 86400 r s
theorem addDays_is {h : O → U → Prop} {self d r : O} {s : U} {k : O → U → Prop} : Tries (addDays W self d r s) k h ↔ AddDaysIs W h self d r s k := by unfold addDays AddDaysIs daysToWait weekly; push []
/-- Whether daylight saving time is in force at the time, by the last item of `time.localtime` -/
abbrev IsDst (h : O → U → Prop) (t : O) (s : U) (k : O → U → Prop) : Prop := Go h (W.call "time.localtime(_)" [t]) s fun x s => Go h (W.call "_[_]" [x, W.int (-1)]) s k
/-- If daylight saving time is not the same now and at the result: with it now, 3600 seconds are added; without it now, 3600 are taken away, unless it is not in force at 3600 seconds before the result. -/
def DstShiftIs (h : O → U → Prop) (t r : O) (s : U) (k : O → U → Prop) : Prop :=
  after x := W.call "_[_]" [t, W.int (-1)]; IsDst W h r s fun y s => after b := W.test "_ != _" [x, y]; if b = true then
    after b := W.truth x; if b = false then
      after q := W.call "_ - _" [r, W.int 3600]; IsDst W h q s fun z s => after b := W.truth z; if b = false then Go h (W.call "_ += _" [r, W.int 0]) s k else Go h (W.call "_ += _" [r, W.int (-3600)]) s k
    else Go h (W.call "_ += _" [r, W.int 3600]) s k
  else gives r
theorem dstShift_is {h : O → U → Prop} {t r : O} {s : U} {k : O → U → Prop} : Tries (dstShift W t r s) k h ↔ DstShiftIs W h t r s k := by unfold dstShift DstShiftIs isDst; push []
/-- The time and `interval` more. But for MIDNIGHT and W: the clock of now (`gmtime` with a true `utc`, else `localtime`), the seconds up to the next time of day at which a file ends, the days up to the day of the week, and, without `utc`, the hour of daylight saving time. -/
def ComputeIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, t) := a
  let go (s : U) : Prop :=
    let clock (c : O) (s : U) : Prop := ToNextIs W h self c s fun r s => after x := W.call "_ + _" [t, r.1]; AddDaysIs W h self r.2 x s fun x s => after u := W.attr "utc" self; after b := W.truth u; if b = false then DstShiftIs W h c x s k else gives x
    after u := W.attr "utc" self; after b := W.truth u; if b = true then Go h (W.call "time.gmtime(_)" [t]) s clock else Go h (W.call "time.localtime(_)" [t]) s clock
  after i := W.attr "interval" self; after r := W.call "_ + _" [t, i];
  WhenIs W h self "MIDNIGHT" s fun b s => if b = true then go s else WeeklyIs W h self s fun b s => if b = true then go s else gives r
theorem compute_only : Only (fun a s R => ComputeIs W a s (Ret R) (Err R)) (computeRollover W) := by same ComputeIs computeRollover [nextDay, toNext_is, addDays_is, dstShift_is, whenIs, weekly]
/-- The time of now as an int; the record is not looked at. False before `rolloverAt`. From then on True; but if something other than a regular file is at the path, the next rollover is computed from now and the answer is False. -/
def TimedShouldIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.call "time.time()" []; after t := W.call "int(_)" [t]; after r := W.attr "rolloverAt" a.1; after b := W.test "_ >= _" [t, r]; if b = true then
    NotRegularIs W h a.1 s fun b s => if b = true then (after r := W.call "_.computeRollover(_)" [a.1, t]; put "rolloverAt" a.1 r; gives (W.bool false)) else gives (W.bool true)
  else gives (W.bool false)
theorem timedShould_only : Only (fun a s R => TimedShouldIs W a s (Ret R) (Err R)) (timedShould W) := by same TimedShouldIs timedShould [wholeNow, notRegular_is]
/-- Without a namer: a name is taken if it begins with the name of the file and a dot, and all of the rest matches the pattern. It is taken with the path of the directory. -/
def MatchPlainIs (h : O → U → Prop) (n : Nat) (self dir base names : O) (s : U) (k : List O → U → Prop) : Prop :=
  after p := W.call "_ + _" [base, W.s "."]; after m := W.num "len(_)" [p];
  Over W h n names [] (fun r f s k => after x := W.call "_[:_]" [f, W.int m]; after b := W.test "_ == _" [x, p]; if b = true then
      after x := W.call "_[_:]" [f, W.int m]; after e := W.attr "extMatch" self; ask b := "_.fullmatch(_)" [e, x]; if b = true then after j := W.call "os.path.join(_, _)" [dir, f]; gives (r ++ [j]) else gives r
    else gives r) s k
theorem matchPlain_is {h : O → U → Prop} {n : Nat} {self d b l : O} {s : U} {k : List O → U → Prop} : Tries (matchPlain W n self d b l s) k h ↔ MatchPlainIs W h n self d b l s k := by unfold matchPlain MatchPlainIs; push [Op.over_is]
/-- With a namer: from each place on at which the pattern is found in the name, the first first, the name that the namer gives for the path of the file, a dot and the date there; the last part of that has to be the name. -/
def MatchNamedIs (h : O → U → Prop) (n : Nat) (self f : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after e := W.attr "extMatch" self; after m := W.call "_.search(_)" [e, f]; While W h (fun m s (k : O ⊕ Bool → U → Prop) =>
    after b := W.truth m; if b = false then gives (.inr false) else
    after g := W.attr "namer" self; after b := W.attr "baseFilename" self; after t := W.call "_ + _" [b, W.s "."]; after x := W.call "_[_]" [m, W.int 0]; after t := W.call "_ + _" [t, x]; after d := W.call "_(_)" [g, t];
    after d := W.call "os.path.basename(_)" [d]; after b := W.test "_ == _" [d, f]; if b = true then gives (.inr true) else
    after e := W.attr "extMatch" self; after i := W.call "_.start()" [m]; after i := W.call "_ + _" [i, W.int 1]; after m := W.call "_.search(_, _)" [e, f, i]; gives (.inl m)) n m s k
theorem matchNamed_is {h : O → U → Prop} {n : Nat} {self f : O} {s : U} {k : Bool → U → Prop} : Tries (matchNamed W n self f s) k h ↔ MatchNamedIs W h n self f s k := by unfold matchNamed MatchNamedIs; push [while_is]
/-- The names of the directory of the file that match. If they are fewer than `backupCount`, an empty list; else they are sorted, and all but the last `backupCount` are the result. -/
def FilesToDeleteIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.attr "baseFilename" a; after p := W.call "os.path.split(_)" [p]; after p := W.pair p; after l := W.call "os.listdir(_)" [p.1];
  let rest (r : List O) (s : U) : Prop := after c := W.attr "backupCount" a; after b := W.test "_ < _" [W.int r.length, c]; if b = true then gives (W.lst []) else
    after l := W.call "_.sort()" [W.lst r]; after m := W.num "len(_)" [l]; after c := W.attr "backupCount" a; after i := W.call "_ - _" [W.int m, c]; Go h (W.call "_[:_]" [l, i]) s k
  after g := W.attr "namer" a; if W.isNone g = true then MatchPlainIs W h n a p.1 p.2 l s rest else
    Over W h n l [] (fun r f s k => MatchNamedIs W h n a f s fun b s => if b = true then after j := W.call "os.path.join(_, _)" [p.1, f]; gives (r ++ [j]) else gives r) s rest
theorem filesToDelete_only (n : Nat) : Only (fun a s R => FilesToDeleteIs W n a s (Ret R) (Err R)) (filesToDelete W n) := by same FilesToDeleteIs filesToDelete [matchPlain_is, matchNamed_is]
/-- `rolloverAt` less `interval`, by `gmtime` with a true `utc`. Else by `localtime`; and if daylight saving time is not the same now and then, an hour is added (if it is in force now) or taken away, and `localtime` is asked again. -/
def StartTupleIs (h : O → U → Prop) (self now : O) (s : U) (k : O → U → Prop) : Prop :=
  after a := W.attr "rolloverAt" self; after i := W.attr "interval" self; after t := W.call "_ - _" [a, i]; after u := W.attr "utc" self; after b := W.truth u; if b = true then Go h (W.call "time.gmtime(_)" [t]) s k else
  after c := W.call "time.localtime(_)" [t]; IsDst W h now s fun x s => after y := W.call "_[_]" [c, W.int (-1)]; after b := W.test "_ != _" [x, y]; if b = true then
    after b := W.truth x; if b = true then after t := W.call "_ + _" [t, W.int 3600]; Go h (W.call "time.localtime(_)" [t]) s k else after t := W.call "_ + _" [t, W.int (-3600)]; Go h (W.call "time.localtime(_)" [t]) s k
  else gives c
theorem startTuple_is {h : O → U → Prop} {self now : O} {s : U} {k : O → U → Prop} : Tries (startTuple W self now s) k h ↔ StartTupleIs W h self now s k := by unfold startTuple StartTupleIs isDst; push []
/-- The new name is made by `rotation_filename` of the path, a dot, and the time at which the file began in the format `suffix`. `rolloverAt` is computed from now. If something has the new name already, that is all: the stream stays open and goes on. Else the stream is closed,
`rotate` is called with the path and the new name, each file of `getFilesToDelete` is removed if `backupCount` is over 0, and the file is opened. -/
def TimedRolloverIs (n : Nat) (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after now := W.call "time.time()" []; after now := W.call "int(_)" [now]; StartTupleIs W h a now s fun c s =>
  after b := W.attr "baseFilename" a; after b := W.call "_ + _" [b, W.s "."]; after x := W.attr "suffix" a; after x := W.call "time.strftime(_, _)" [x, c]; after x := W.call "_ + _" [b, x]; after y := W.call "_.rotation_filename(_)" [a, x];
  after r := W.call "_.computeRollover(_)" [a, now]; put "rolloverAt" a r; ask b := "os.path.exists(_)" [y]; if b = false then
    CloseStreamIs W h a s fun s => after b := W.attr "baseFilename" a; then! W.call "_.rotate(_, _)" [a, b, y]; after c := W.attr "backupCount" a; after b := W.test "_ > _" [c, W.int 0];
    if b = true then after l := W.call "_.getFilesToDelete()" [a]; Over W h n l () (fun _ f s k => then! W.call "os.remove(_)" [f]; gives ()) s fun _ s => OpenStreamIs W h a s fun s => gives () else OpenStreamIs W h a s fun s => gives ()
  else gives ()
theorem timedRollover_only (n : Nat) : Only (fun a s R => TimedRolloverIs W n a s (Ret R) (Err R)) (timedRollover W n) := by same TimedRolloverIs timedRollover [wholeNow, startTuple_is, closeStream_is, openStream_is]

/-! ### WatchedFileHandler -/

/-- What `logging.FileHandler` does at its start, with the mode `a` if none is given; then `dev` and `ino` are -1, and `_statstream` puts those of the open file in their place. -/
def WatchedInitIs (a : O × FileArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, a) := a
  TextEncodingIs W h (a.mode.getD (W.s "a")) (a.encoding.getD W.none) s fun e s =>
  then! W.call "logging.FileHandler.__init__(_, _, mode=_, encoding=_, delay=_, errors=_)" [self, a.filename, a.mode.getD (W.s "a"), e, a.delay.getD (W.bool false), a.errors.getD W.none];
  put "dev" self (W.int (-1)); put "ino" self (W.int (-1)); then! W.call "_._statstream()" [self]; gives ()
theorem watchedInit_only : Only (fun a s R => WatchedInitIs W a s (Ret R) (Err R)) (watchedInit W) := by same WatchedInitIs watchedInit [textEncoding_is]
/-- Nothing without a stream; else `dev` and `ino` are those that `os.fstat` gives for the number of the stream. -/
def StatStreamIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.attr "stream" a; if W.isNone t = false then
    after t := W.attr "stream" a; after n := W.call "_.fileno()" [t]; after st := W.call "os.fstat(_)" [n]; after d := W.attr "st_dev" st; put "dev" a d; after i := W.attr "st_ino" st; put "ino" a i; gives ()
  else gives ()
theorem statStream_only : Only (fun a s R => StatStreamIs W a s (Ret R) (Err R)) (statStream W) := by same StatStreamIs statStream []
/-- The path has another `st_dev` or `st_ino` than the handler has kept, or is not there (FileNotFoundError); any other exception of `os.stat` goes on. -/
def ChangedIs (h : O → U → Prop) (self : O) (s : U) (k : Bool → U → Prop) : Prop :=
  let bad := Exc W "FileNotFoundError" (fun _ s => gives true) h
  Go bad (W.attr "baseFilename" self) s fun p s => Go bad (W.call "os.stat(_)" [p]) s fun st s => Go bad (W.attr "st_dev" st) s fun x s => Go bad (W.attr "dev" self) s fun y s => Go bad (W.test "_ != _" [x, y]) s fun b s =>
  if b = true then gives true else Go bad (W.attr "st_ino" st) s fun x s => Go bad (W.attr "ino" self) s fun y s => Go bad (W.test "_ != _" [x, y]) s k
theorem changed_is {h : O → U → Prop} {self : O} {s : U} {k : Bool → U → Prop} : Tries (changed W self s) k h ↔ ChangedIs W h self s k := by unfold changed ChangedIs; push [Lg.orM]
/-- Nothing without a stream, or if the path is still the file that is open. Else the stream is flushed and closed, the handler has no stream (which stays so if the opening fails), the file is opened, and `_statstream` is called. After an exception of the flush or the closing the
old stream stays. -/
def ReopenIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.attr "stream" a; if W.isNone t = false then ChangedIs W h a s fun b s => if b = true then
      after t := W.attr "stream" a; then! W.call "_.flush()" [t]; after t := W.attr "stream" a; then! W.call "_.close()" [t]; put "stream" a W.none; after t := W.call "_._open()" [a]; put "stream" a t; then! W.call "_._statstream()" [a]; gives ()
    else gives ()
  else gives ()
theorem reopen_only : Only (fun a s R => ReopenIs W a s (Ret R) (Err R)) (reopenIfNeeded W) := by same ReopenIs reopenIfNeeded [changed_is]
/-- `reopenIfNeeded`; an Exception of it goes to `handleError` with the record, which is not written then. Else the record is written as `logging.FileHandler` does, and an exception of that goes on. -/
def WatchedEmitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Go (Exc W "Exception" (fun _ s => then! W.call "_.handleError(_)" [a.1, a.2]; gives ()) h) (W.call "_.reopenIfNeeded()" [a.1]) s fun _ s => then! W.call "logging.FileHandler.emit(_, _)" [a.1, a.2]; gives ()
theorem watchedEmit_only : Only (fun a s R => WatchedEmitIs W a s (Ret R) (Err R)) (watchedEmit W) := by same WatchedEmitIs watchedEmit []
end
end PyLean.TextLibs.Lh
