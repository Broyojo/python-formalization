import PyLean.TextLibs.Lg.Conf

/-! What basicConfig and the functions of the module in Lib/logging/__init__.py do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join RaiseF OneOf Over)
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries cs tries_congr)

section
variable {U O : Type} (W : World U O)

/-- `kwargs.pop(n, d)` -/
abbrev Pop (h : O → U → Prop) (kw : O) (n : String) (d : O) (s : U) (k : O → U → Prop) : Prop := Go h (W.call "_.pop(_, _)" [kw, W.s n, d]) s k
/-- `n in kwargs` -/
abbrev Given (h : O → U → Prop) (kw : O) (n : String) (s : U) (k : Bool → U → Prop) : Prop := Go h (W.test "_ in _" [W.s n, kw]) s k
/-- Whether the root logger has no handler now -/
abbrev Bare (h : O → U → Prop) (s : U) (k : Bool → U → Prop) : Prop := Go h (W.attr "handlers" (W.glob "root")) s fun l s => Go h (W.num "len(_)" [l]) s fun n s => k (n == 0) s
/-- ValueError for `stream` with `filename`, and for one of them with `handlers`; a handlers argument of None is none. -/
def ClashIs (h : O → U → Prop) (kw handlers : O) (s : U) (k : U → Prop) : Prop :=
  let bad (s : U) : Prop := raises "ValueError" (cs "'stream' or 'filename' should not be specified together with 'handlers'")
  if W.isNone handlers = true then
    Given W h kw "stream" s fun b s => if b = true then Given W h kw "filename" s fun b s => if b = true then raises "ValueError" (cs "'stream' and 'filename' should not be specified together") else k s else k s
  else Given W h kw "stream" s fun b s => if b = true then bad s else Given W h kw "filename" s fun b s => if b = true then bad s else k s
theorem clash_is {h : O → U → Prop} {kw l : O} {s : U} {k : Unit → U → Prop} : Tries (clash W kw l s) k h ↔ ClashIs W h kw l s (k ()) := by
  unfold clash ClashIs given; push [andM, orM, ite_true, Bool.false_eq_true, ite_false]
/-- A FileHandler for a true `filename`, with `filemode` (`a`); a mode with `b` takes the encoding as it is and no errors, any other the encoding through `io.text_encoding`, and the errors. Else a StreamHandler for `stream`. -/
def MakeHandlerIs (h : O → U → Prop) (kw encoding errors : O) (s : U) (k : O → U → Prop) : Prop :=
  Pop W h kw "filename" W.none s fun f s => Pop W h kw "filemode" (W.s "a") s fun mode s => after b := W.truth f; if b = true then
    after b := W.test "_ in _" [W.s "b", mode]; if b = true then Go h (W.call "FileHandler(_, _, encoding=_, errors=_)" [f, mode, encoding, W.none]) s k else
    after e := W.call "io.text_encoding(_)" [encoding]; Go h (W.call "FileHandler(_, _, encoding=_, errors=_)" [f, mode, e, errors]) s k
  else Pop W h kw "stream" W.none s fun t s => Go h (W.call "StreamHandler(_)" [t]) s k
theorem makeHandler_is {h : O → U → Prop} {kw e r : O} {s : U} {k : O → U → Prop} : Tries (makeHandler W kw e r s) k h ↔ MakeHandlerIs W h kw e r s k := by unfold makeHandler MakeHandlerIs pop; push []
/-- `formatter` as it is given; `datefmt`, `format` or `style` with it are ValueError, in this order. Else a Formatter of `format`, `datefmt` and `style`; a style that is not known is ValueError, and the format is that of the style if it is left out. -/
def MakeFormatterIs (h : O → U → Prop) (kw : O) (s : U) (k : O → U → Prop) : Prop :=
  Pop W h kw "formatter" W.none s fun f s => if W.isNone f = true then
    Pop W h kw "datefmt" W.none s fun d s => Pop W h kw "style" (W.s "%") s fun style s => after b := W.test "_ in _" [style, W.glob "_STYLES"];
    if b = false then after l := W.call "_.keys()" [W.glob "_STYLES"]; after t := W.call "_.join(_)" [W.s ",", l]; RaiseF W h "ValueError" "Style must be one of: %s" t s else
    after p := W.call "_[_]" [W.glob "_STYLES", style]; after x := W.call "_[_]" [p, W.int 1]; Pop W h kw "format" x s fun fs s => Go h (W.call "Formatter(_, _, _)" [fs, d, style]) s k
  else Given W h kw "datefmt" s fun b s => if b = true then raises "ValueError" (cs "'datefmt' should not be specified together with 'formatter'") else
    Given W h kw "format" s fun b s => if b = true then raises "ValueError" (cs "'format' should not be specified together with 'formatter'") else
    Given W h kw "style" s fun b s => if b = true then raises "ValueError" (cs "'style' should not be specified together with 'formatter'") else gives f
theorem makeFormatter_is {h : O → U → Prop} {kw : O} {s : U} {k : O → U → Prop} : Tries (makeFormatter W kw s) k h ↔ MakeFormatterIs W h kw s k := by
  unfold makeFormatter MakeFormatterIs pop given; push [failF, fmt, join, RaiseF]
/-- A handler without a formatter gets this one; then the root logger gets the handler. -/
def HangIs (h : O → U → Prop) (f x : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after g := W.attr "formatter" x; if W.isNone g = true then (then! W.call "_.setFormatter(_)" [x, f]; then! W.call "_.addHandler(_)" [W.glob "root", x]; gives ()) else then! W.call "_.addHandler(_)" [W.glob "root", x]; gives ()
theorem hang_is {h : O → U → Prop} {f x : O} {s : U} {k : Unit → U → Prop} : Tries (hang W f x s) k h ↔ HangIs W h f x s k := by unfold hang HangIs; push []
/-- All with the lock of the module. `force`, `encoding` and `errors` are taken out first. With a true `force` each handler of a copy of the list of the root logger is removed from it and then closed. If the root logger has handlers now, that is all, and no
other argument is looked at. Else, in this order: the clash of `handlers`, `stream` and `filename`; without `handlers` the one handler is made (its file opened) before the formatter is checked, with them the formatter is made before the first of them is
taken; the handlers are hung; a `level` that is not None is set; and only then are arguments that are left over a ValueError, when the root logger is configured already. -/
def BasicConfigIs (n : Nat) (kw : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Locked W h s k fun s k h =>
  Pop W h kw "force" (W.bool false) s fun force s => Pop W h kw "encoding" W.none s fun encoding s => Pop W h kw "errors" (W.s "backslashreplace") s fun errors s =>
  let left (s : U) : Prop := after b := W.truth kw; if b = true then after l := W.call "_.keys()" [kw]; after t := W.call "_.join(_)" [W.s ", ", l]; RaiseF W h "ValueError" "Unrecognised argument(s): %s" t s else gives ()
  let level (_ : Unit) (s : U) : Prop := Pop W h kw "level" W.none s fun l s => if W.isNone l = false then (then! W.call "_.setLevel(_)" [W.glob "root", l]; left s) else left s
  let main (s : U) : Prop := Bare W h s fun b s => if b = true then
      Pop W h kw "handlers" W.none s fun l s => ClashIs W h kw l s fun s =>
      if W.isNone l = true then MakeHandlerIs W h kw encoding errors s fun x s => MakeFormatterIs W h kw s fun f s => HangIs W h f x s level
      else MakeFormatterIs W h kw s fun f s => Over W h n l () (fun _ x s k => HangIs W h f x s k) s level
    else gives ()
  after b := W.truth force; if b = true then
    after l := W.attr "handlers" (W.glob "root"); after l := W.call "_[:]" [l]; Over W h n l () (fun _ x s k => then! W.call "_.removeHandler(_)" [W.glob "root", x]; then! W.call "_.close()" [x]; gives ()) s fun _ s => main s
  else main s
theorem basicConfig_only (n : Nat) : Only (fun a s R => BasicConfigIs W n a s (Ret R) (Err R)) (basicConfig W n) := by
  same BasicConfigIs basicConfig [pop, dropAll, bare, configure, clash_is, makeHandler_is, makeFormatter_is, hang_is, RaiseF]
/-- The root logger for a false name, one that is left out, and the text that is the name of the root logger; else the logger of the manager for the name, also for one that is no text. -/
def ModGetLoggerIs (a : Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let name := a.getD W.none
  let get (s : U) : Prop := after m := W.call "Logger.manager" []; Go h (W.call "_.getLogger(_)" [m, name]) s k
  after b := W.truth name; if (!b) = true then gives (W.glob "root") else after b := W.test "isinstance(_, str)" [name]; if b = true then
    after n := W.attr "name" (W.glob "root"); after b := W.test "_ == _" [name, n]; if b = true then gives (W.glob "root") else get s
  else get s
theorem getLogger_only : Only (fun a s R => ModGetLoggerIs W a s (Ret R) (Err R)) (getLogger W) := by same ModGetLoggerIs getLogger []
/-- `basicConfig()` if the root logger has no handler; then the method `n` of the root logger with all that was given. -/
def RootDoIs {A : Type} (n : String) (l : A → List O) (a : A) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let go (s : U) : Prop := then! W.call n (W.glob "root" :: l a); gives ()
  Bare W h s fun b s => if b = true then (then! W.call "basicConfig()" []; go s) else go s
theorem rootLog_only (n : String) : Only (fun a s R => RootDoIs W n (fun (a : O × O × O) => [a.1, a.2.1, a.2.2]) a s (Ret R) (Err R)) (rootLog W n) := by same RootDoIs rootLog [bare]
theorem modLog_only : Only (fun a s R => RootDoIs W "_.log(_, _, *_, **_)" (fun (a : O × O × O × O) => [a.1, a.2.1, a.2.2.1, a.2.2.2]) a s (Ret R) (Err R)) (modLog W) := by same RootDoIs modLog [bare]
/-- The call `n` with all that was given; its value is dropped. -/
def GoesToIs {A : Type} (n : String) (l : A → List O) (a : A) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call n (l a); gives ()
theorem modFatal_only : Only (fun a s R => GoesToIs W "critical(_, *_, **_)" (fun (a : O × O × O) => [a.1, a.2.1, a.2.2]) a s (Ret R) (Err R)) (modFatal W) := by same GoesToIs modFatal []
/-- `exc_info` is True if it is left out. -/
theorem modException_only : Only (fun a s R => GoesToIs W "error(_, *_, exc_info=_, **_)" (fun (a : O × O × O × Option O) => [a.1, a.2.1, a.2.2.2.getD (W.bool true), a.2.2.1]) a s (Ret R) (Err R)) (modException W) := by
  same GoesToIs modException []
/-- A DeprecationWarning for the caller, then `warning` with all that was given -/
def ModWarnIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "_.warn(_, _, _)" [W.glob "warnings", W.s "The 'warn' function is deprecated, use 'warning' instead", W.glob "DeprecationWarning", W.int 2]; then! W.call "warning(_, *_, **_)" [a.1, a.2.1, a.2.2]; gives ()
theorem modWarn_only : Only (fun a s R => ModWarnIs W a s (Ret R) (Err R)) (modWarn W) := by same ModWarnIs modWarn []
/-- `disable` of the manager of the root logger is the level, CRITICAL (50) if none is given; then that manager empties all caches. -/
def DisableIs (a : Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after m := W.attr "manager" (W.glob "root"); put "disable" m (a.getD (W.int 50)); after m := W.attr "manager" (W.glob "root"); then! W.call "_._clear_cache()" [m]; gives ()
theorem disable_only : Only (fun a s R => DisableIs W a s (Ret R) (Err R)) (disable W) := by same DisableIs disable []
/-- With a file: the function that was kept gets all six arguments, if there is one; nothing if not. Without a file: the text of `warnings.formatwarning`, without the file, goes as its `str` to `warning` of the logger `py.warnings`, as the message without
arguments; that logger gets a NullHandler first if it has no handler. -/
def ShowWarningIs (a : WarnArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let file := a.file.getD W.none
  let line := a.line.getD W.none
  if W.isNone file = false then after f := W.call "_warnings_showwarning" []; if W.isNone f = false then
      after f := W.call "_warnings_showwarning" []; then! W.call "_(_, _, _, _, _, _)" [f, a.message, a.category, a.filename, a.lineno, file, line]; gives ()
    else gives ()
  else after t := W.call "_.formatwarning(_, _, _, _, _)" [W.glob "warnings", a.message, a.category, a.filename, a.lineno, line]; after l := W.call "getLogger(_)" [W.s "py.warnings"];
    let say (s : U) : Prop := after t := W.call "str(_)" [t]; then! W.call "_.warning(_)" [l, t]; gives ()
    after x := W.attr "handlers" l; after b := W.truth x; if b = false then (after x := W.call "NullHandler()" []; then! W.call "_.addHandler(_)" [l, x]; say s) else say s
theorem showWarning_only : Only (fun a s R => ShowWarningIs W a s (Ret R) (Err R)) (showWarning W) := by same ShowWarningIs showWarning []
/-- True: `warnings.showwarning` is kept and `_showwarning` put in its place, unless one is kept already. False: the kept one is put back and no longer kept, if there is one. -/
def CaptureIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.truth a; after f := W.call "_warnings_showwarning" [];
  if b = true then if W.isNone f = true then (after g := W.attr "showwarning" (W.glob "warnings"); then! W.call "_warnings_showwarning = _" [g]; Go h (W.setattr "showwarning" (W.glob "warnings") (W.glob "_showwarning")) s k) else gives ()
  else if W.isNone f = false then (after g := W.call "_warnings_showwarning" []; put "showwarning" (W.glob "warnings") g; then! W.call "_warnings_showwarning = _" [W.none]; gives ()) else gives ()
theorem captureWarnings_only : Only (fun a s R => CaptureIs W a s (Ret R) (Err R)) (captureWarnings W) := by
  same CaptureIs captureWarnings []; nx; split <;> rename_i c <;> simp only [c, ite_true, ite_false, Bool.false_eq_true]
/-- `__version__` and `__date__`: a deprecation for 3.20, then the text for the name. AttributeError with the repr of any other name. -/
def GetattrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := OneOf W h a ["__version__", "__date__"] s fun b s => if b = true then
    then! W.call "from warnings import _deprecated" []; then! W.call "_deprecated(_, remove=_)" [a, W.tup [W.int 3, W.int 20]]; Go h (W.call "{_: _, _: _}[_]" [W.s "__version__", W.s "0.5.1.2", W.s "__date__", W.s "07 February 2010", a]) s k
  else after t := W.repr a; raises "AttributeError" (cs "module 'logging' has no attribute " ++ t)
theorem moduleGetattr_only : Only (fun a s R => GetattrIs W a s (Ret R) (Err R)) (moduleGetattr W) := by same GetattrIs moduleGetattr []
end
end PyLean.TextLibs.Lg
