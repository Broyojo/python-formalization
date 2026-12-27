import PyLean.TextLibs.Lf.File

/-! What fileConfig, its helpers, the converting containers and BaseConfigurator of Lib/logging/config.py do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Lf

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (now nowIs onAll tries_onAll failF while_is Now NowIs)
open PyLean.TextLibs.Op (fmt join RaiseF Over over_is)
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries cs tries_congr)

section
variable {U O : Type} (W : World U O)

/-- `l[x]` -/
abbrev Idx (h : O → U → Prop) (l x : O) (s : U) (k : O → U → Prop) : Prop := Go h (W.call "_[_]" [l, x]) s k
theorem idx_is {h : O → U → Prop} {l x : O} {s : U} {k : O → U → Prop} : Tries (idx W l x s) k h ↔ Idx W h l x s k := Iff.rfl
/-- `x in l` -/
abbrev IsIn (h : O → U → Prop) (x l : O) (s : U) (k : Bool → U → Prop) : Prop := Go h (W.test "_ in _" [x, l]) s k
theorem isIn_is {h : O → U → Prop} {l x : O} {s : U} {k : Bool → U → Prop} : Tries (isIn W x l s) k h ↔ IsIn W h x l s k := Iff.rfl
/-- The new exception gets `e` as its cause and is raised. -/
abbrev RaiseFrom (h : O → U → Prop) (c : String) (m e : O) (s : U) : Prop := Go h (W.setattr "__cause__" (W.exc c [m]) e) s fun _ s => h (W.exc c [m]) s
theorem raiseFrom_is {α : Type} {h : O → U → Prop} {c : String} {m e : O} {s : U} {k : α → U → Prop} : Tries (raiseFrom W c m e s) k h ↔ RaiseFrom W h c m e s := by unfold raiseFrom RaiseFrom; push []
/-- The same with the text `t % x` -/
abbrev FailFrom (h : O → U → Prop) (c t : String) (x e : O) (s : U) : Prop := Go h (W.call "_ % _" [W.str (cs t), x]) s fun m s => RaiseFrom W h c m e s
theorem failFrom_is {α : Type} {h : O → U → Prop} {c t : String} {x e : O} {s : U} {k : α → U → Prop} : Tries (failFrom W c t x e s) k h ↔ FailFrom W h c t x e s := by unfold failFrom FailFrom; push [fmt, raiseFrom_is]
end
/-- The words of this file and the statement `g` for the function `f` -/
macro "same_f " f:ident g:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| same $f $g [idx_is, isIn_is, raiseFrom_is, failFrom_is, Idx, IsIn, RaiseFrom, FailFrom, RaiseF, ExcAny, $l,*])
macro "push_f " f:ident g:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (unfold $f $g; push [ite_true, ite_false, eq_self, Bool.false_eq_true, Bool.true_eq_false, over_is, while_is, fmt, now, failF, tries_onAll, idx_is, isIn_is, raiseFrom_is, failFrom_is, Idx, IsIn, RaiseFrom, FailFrom, RaiseF, ExcAny, Now, $l,*]))
section
variable {U O : Type} (W : World U O)

/-- The text split at each comma, each part stripped, by `_strip_spaces` -/
def SplitKeysIs (h : O → U → Prop) (l : O) (s : U) (k : O → U → Prop) : Prop := after x := W.call "_.split(_)" [l, W.s ","]; Go h (W.call "_strip_spaces(_)" [x]) s k
theorem splitKeys_is {h : O → U → Prop} {l : O} {s : U} {k : O → U → Prop} : Tries (splitKeys W l s) k h ↔ SplitKeysIs W h l s k := by push_f splitKeys SplitKeysIs []

/-! ### fileConfig -/

/-- A new ConfigParser with the defaults reads the file: with `read_file` if it has `readline`, else with `read` and the encoding that `io.text_encoding` gives. A ParsingError of any of it becomes a RuntimeError with the name and the text of the error, without a cause of its own. What `read`
gives, the list of the files that it could read, is not looked at. -/
def NewParserIs (h : O → U → Prop) (fname defaults encoding : O) (s : U) (k : O → U → Prop) : Prop :=
  let bad := Exc W "configparser.ParsingError" (fun e s => after a := W.text fname; after b := W.text e; raises "RuntimeError" (a ++ cs " is invalid: " ++ b)) h
  Go bad (W.call "configparser.ConfigParser(_)" [defaults]) s fun cp s => Go bad (W.test "hasattr(_, 'readline')" [fname]) s fun b s =>
    if b = true then Go bad (W.call "_.read_file(_)" [cp, fname]) s fun _ s => gives cp
    else Go bad (W.call "io.text_encoding(_)" [encoding]) s fun e s => Go bad (W.call "_.read(_, encoding=_)" [cp, fname, e]) s fun _ s => gives cp
theorem newParser_is {h : O → U → Prop} {f d e : O} {s : U} {k : O → U → Prop} : Tries (newParser W f d e s) k h ↔ NewParserIs W h f d e s k := by push_f newParser NewParserIs []
/-- A `fname` that is a str must exist (else FileNotFoundError) and have a size that is not 0 (else RuntimeError). A RawConfigParser is used as it is; anything else is read by a new parser. The formatters are made before the lock is taken. Under `logging._lock`, in this order: the existing
handlers are cleared, the handlers are made, the loggers are set with them and `disable_existing_loggers` (True if it is left out). -/
def FileConfigIs (a : FileArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let rest (cp : O) (s : U) : Prop :=
    after f := W.call "_create_formatters(_)" [cp]; after l := W.call "logging._lock" [];
    Within W h l s k fun _ s k h =>
      then! W.call "_clearExistingHandlers()" []; after hs := W.call "_install_handlers(_, _)" [cp, f];
      then! W.call "_install_loggers(_, _, _)" [cp, hs, a.disable.getD (W.bool true)]; gives ()
  let read (s : U) : Prop :=
    after b := W.test "isinstance(_, configparser.RawConfigParser)" [a.fname];
    if b = true then rest a.fname s else NewParserIs W h a.fname (a.defaults.getD W.none) (a.encoding.getD W.none) s rest
  then! W.call "import configparser" []; after b := W.test "isinstance(_, str)" [a.fname]; if b = true then
    ask b := "os.path.exists(_)" [a.fname]; if b = false then (after t := W.text a.fname; raises "FileNotFoundError" (t ++ cs " doesn't exist")) else
    ask b := "os.path.getsize(_)" [a.fname]; if b = false then (after t := W.text a.fname; raises "RuntimeError" (t ++ cs " is an empty file")) else read s
  else read s
theorem fileConfig_only : Only (fun a s R => FileConfigIs W a s (Ret R) (Err R)) (fileConfig W) := by same_f FileConfigIs fileConfig [readConfig, newParser_is]
/-- The attribute `n` of `found`; after an AttributeError of it, and of no other exception, `imp` is called with the dotted name and the attribute is asked for once more. -/
def AttrOrImportIs (h : O → U → Prop) (imp : O → U → (Unit → U → Prop) → Prop) (found used n : O) (s : U) (k : O → U → Prop) : Prop :=
  Go (Exc W "AttributeError" (fun _ s => imp used s fun _ s => Go h (W.call "getattr(_, _)" [found, n]) s k) h) (W.call "getattr(_, _)" [found, n]) s k
theorem attrOrImport_is {h : O → U → Prop} {imp : O → M U O Unit} {f u n : O} {s : U} {k : O → U → Prop} : Tries (attrOrImport W imp f u n s) k h ↔ AttrOrImportIs W h (fun x s k => Tries (imp x s) k h) f u n s k := by push_f attrOrImport AttrOrImportIs []
/-- The name is split at its dots, and the first part is imported. For each part after it the dotted name so far grows by a dot and the part, and the attribute of what was found before is the next thing; if it is missing, the dotted name is imported and the attribute asked for again. The last thing is the result. -/
def ResolveNameIs (n : Nat) (name : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after name := W.call "_.split(_)" [name, W.s "."]; after used := W.call "_.pop(_)" [name, W.int 0]; after found := W.call "__import__(_)" [used];
  Over W h n name (used, found) (fun b n s k =>
    after u := W.call "_ + _" [b.1, W.s "."]; after u := W.call "_ + _" [u, n];
    AttrOrImportIs W h (fun x s k => then! W.call "__import__(_)" [x]; gives ()) b.2 u n s fun f s => k (u, f) s) s fun r s => gives r.2
theorem resolveName_only (n : Nat) : Only (fun a s R => ResolveNameIs W n a s (Ret R) (Err R)) (resolveName W n) := by same_f ResolveNameIs resolveName [attrOrImport_is]
/-- `map(str.strip, alist)`: nothing is stripped before the result is walked. -/
def StripSpacesIs (l : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "map(_, _)" [W.glob "str.strip", l]) s k
theorem stripSpaces_only : Only (fun a s R => StripSpacesIs W a s (Ret R) (Err R)) (stripSpaces W) := by same_f StripSpacesIs stripSpaces []
/-- The option of the section as it is written, without interpolation; `f` if it is missing -/
abbrev OptionIs (h : O → U → Prop) (cp sect : O) (n : String) (f : O) (s : U) (k : O → U → Prop) : Prop := Go h (W.call "_.get(_, _, raw=_, fallback=_)" [cp, sect, W.s n, W.bool true, f]) s k
theorem option_is {h : O → U → Prop} {cp x : O} {n : String} {f : O} {s : U} {k : O → U → Prop} : Tries (option W cp x n f s) k h ↔ OptionIs W h cp x n f s k := Iff.rfl
/-- The text is evaluated with the names of the module logging. -/
abbrev EvalIn (h : O → U → Prop) (x : O) (s : U) (k : O → U → Prop) : Prop := after d := W.call "vars(_)" [W.glob "logging"]; Go h (W.call "eval(_, _)" [x, d]) s k
theorem evalIn_is {h : O → U → Prop} {x : O} {s : U} {k : O → U → Prop} : Tries (evalIn W x s) k h ↔ EvalIn W h x s k := by unfold evalIn; push []
/-- One formatter: `format`, `datefmt`, `style` (`%` if it is missing) and `defaults` of the section `formatter_<name>`, all raw. The class is `logging.Formatter`, or what `_resolve` gives for a true option `class`. It is called with the first three, and with the value of the text `defaults` only if there is that
option. What it gives is kept under the name. -/
def OneFormatterIs (h : O → U → Prop) (cp fs form : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after sect := W.call "_ % _" [W.s "formatter_%s", form];
  OptionIs W h cp sect "format" W.none s fun f s => OptionIs W h cp sect "datefmt" W.none s fun d s => OptionIs W h cp sect "style" (W.s "%") s fun y s => OptionIs W h cp sect "defaults" W.none s fun df s =>
  Idx W h cp sect s fun o s => after cn := W.call "_.get(_)" [o, W.s "class"]; after b := W.truth cn;
  let keep (x : O) (s : U) : Prop := then! W.call "_[_] = _" [fs, form, x]; gives ()
  let make (c : O) (s : U) : Prop := if W.isNone df = false then EvalIn W h df s fun v s => Go h (W.call "_(_, _, _, defaults=_)" [c, f, d, y, v]) s keep else Go h (W.call "_(_, _, _)" [c, f, d, y]) s keep
  if b = true then Go h (W.call "_resolve(_)" [cn]) s make else make (W.glob "logging.Formatter") s
theorem oneFormatter_is {h : O → U → Prop} {cp fs form : O} {s : U} {k : Unit → U → Prop} : Tries (oneFormatter W cp fs form s) k h ↔ OneFormatterIs W h cp fs form s k := by push_f oneFormatter OneFormatterIs [option_is, OptionIs, evalIn_is, EvalIn]
/-- A new empty dict if `keys` of the section `formatters` is empty; else a new dict with one formatter for each name in `keys`, in that order -/
def CreateFormattersIs (n : Nat) (cp : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Idx W h cp (W.s "formatters") s fun x s => Idx W h x (W.s "keys") s fun l s => after c := W.num "len(_)" [l]; if c = 0 then Go h (W.call "{}" []) s k else
  SplitKeysIs W h l s fun l s => after fs := W.call "{}" []; Over W h n l () (fun _ form s k => OneFormatterIs W h cp fs form s k) s fun _ s => gives fs
theorem createFormatters_only (n : Nat) : Only (fun a s R => CreateFormattersIs W n a s (Ret R) (Err R)) (createFormatters W n) := by same_f CreateFormattersIs createFormatters [splitKeys_is, oneFormatter_is]
/-- One handler, from the section `handler_<name>`. The class is the value of the text `class`; after an AttributeError or NameError of that, and no other exception, it is what `_resolve` gives for the text. It is called with the values of `args` (`()` if missing) and `kwargs` (`{}` if missing). Then: the name is set;
the level, if there is the option; the formatter with the name in `formatter`, if that is not empty; and for a MemoryHandler with a `target` that is not empty the pair of the handler and that name is kept for later. The handler is kept under its name. -/
def OneHandlerIs (h : O → U → Prop) (cp fs hs fix hand : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after t := W.call "_ % _" [W.s "handler_%s", hand]; Idx W h cp t s fun sect s => Idx W h sect (W.s "class") s fun kl s => after f := W.call "_.get(_, _)" [sect, W.s "formatter", W.s ""];
  let made (kl : O) (s : U) : Prop :=
    after t := W.call "_.get(_, _)" [sect, W.s "args", W.s "()"]; EvalIn W h t s fun args s => after t := W.call "_.get(_, _)" [sect, W.s "kwargs", W.s "{}"]; EvalIn W h t s fun kw s =>
    after x := W.call "_(*_, **_)" [kl, args, kw]; put "name" x hand;
    let keep (s : U) : Prop := then! W.call "_[_] = _" [hs, hand, x]; gives ()
    let target (s : U) : Prop := after b := W.test "issubclass(_, logging.handlers.MemoryHandler)" [kl]; if b = true then
        (after t := W.call "_.get(_, _)" [sect, W.s "target", W.s ""]; after c := W.num "len(_)" [t]; if c = 0 then keep s else then! W.call "_.append(_)" [fix, W.tup [x, t]]; keep s) else keep s
    let form (s : U) : Prop := after c := W.num "len(_)" [f]; if c = 0 then target s else Idx W h fs f s fun y s => then! W.call "_.setFormatter(_)" [x, y]; target s
    IsIn W h (W.s "level") sect s fun b s => if b = true then Idx W h sect (W.s "level") s fun l s => (then! W.call "_.setLevel(_)" [x, l]; form s) else form s
  let named (e : O) (s : U) : Prop := Go h (W.call "_resolve(_)" [kl]) s made
  let bad := ExcAny W ["AttributeError", "NameError"] named h
  Go bad (W.call "vars(_)" [W.glob "logging"]) s fun d s => Go bad (W.call "eval(_, _)" [kl, d]) s made
theorem oneHandler_is {h : O → U → Prop} {cp fs hs fix hand : O} {s : U} {k : Unit → U → Prop} : Tries (oneHandler W cp fs hs fix hand s) k h ↔ OneHandlerIs W h cp fs hs fix hand s k := by push_f oneHandler OneHandlerIs [evalIn_is, EvalIn, ne_eq, ite_not]
/-- A new empty dict if `keys` of the section `handlers` is empty; else a new dict with one handler for each name in `keys`, in that order. When all are made, each MemoryHandler that named a target gets the handler of that name from the dict, so a target may come later in `keys`. -/
def InstallHandlersIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Idx W h a.1 (W.s "handlers") s fun x s => Idx W h x (W.s "keys") s fun l s => after c := W.num "len(_)" [l]; if c = 0 then Go h (W.call "{}" []) s k else
  SplitKeysIs W h l s fun l s => after hs := W.call "{}" []; after fix := W.call "[]" []; Over W h n l () (fun _ hand s k => OneHandlerIs W h a.1 a.2 hs fix hand s k) s fun _ s =>
  Over W h n fix () (fun _ x s k => after p := W.pair x; Idx W h hs p.2 s fun t s => then! W.call "_.setTarget(_)" [p.1, t]; gives ()) s fun _ s => gives hs
theorem installHandlers_only (n : Nat) : Only (fun a s R => InstallHandlersIs W n a s (Ret R) (Err R)) (installHandlers W n) := by same_f InstallHandlersIs installHandlers [splitKeys_is, oneHandler_is]
/-- The root logger is read once. For each name of `existing`, in order: what the manager has under it. If the name is in `child_loggers`: a placeholder stays; a logger gets the level 0 by `setLevel`, a new empty list of handlers and `propagate` True; `disabled` is not touched.
If it is not: `disabled` becomes the third argument, on a placeholder too. -/
def ExistingLoggersIs (n : Nat) (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (existing, children, disable) := a
  after root := W.call "logging.root" [];
  Over W h n existing () (fun _ log s k =>
    after m := W.attr "manager" root; after d := W.attr "loggerDict" m; Idx W h d log s fun x s => IsIn W h log children s fun b s => if b = true then
      after b := W.test "isinstance(_, logging.PlaceHolder)" [x]; if b = false then (then! W.call "_.setLevel(_)" [x, W.int 0]; after l := W.call "[]" []; put "handlers" x l; put "propagate" x (W.bool true); gives ()) else gives ()
    else Go h (W.setattr "disabled" x disable) s k) s k
theorem existingLoggers_only (n : Nat) : Only (fun a s R => ExistingLoggersIs W n a s (Ret R) (Err R)) (existingLoggers W n) := by same_f ExistingLoggersIs existingLoggers []
/-- A new sorted list of the names that the manager of the root logger has -/
def LoggerNamesIs (h : O → U → Prop) (root : O) (s : U) (k : O → U → Prop) : Prop :=
  after m := W.attr "manager" root; after d := W.attr "loggerDict" m; after x := W.call "_.keys()" [d]; after l := W.call "list(_)" [x]; then! W.call "_.sort()" [l]; gives l
theorem loggerNames_is {h : O → U → Prop} {r : O} {s : U} {k : O → U → Prop} : Tries (loggerNames W r s) k h ↔ LoggerNamesIs W h r s k := by push_f loggerNames LoggerNamesIs []
/-- `removeHandler` for each handler of a copy of the list that the logger has -/
def DropHandlersIs (h : O → U → Prop) (n : Nat) (x : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after l := W.attr "handlers" x; after l := W.call "_[:]" [l]; Over W h n l () (fun _ y s k => then! W.call "_.removeHandler(_)" [x, y]; gives ()) s k
theorem dropHandlers_is {h : O → U → Prop} {n : Nat} {x : O} {s : U} {k : Unit → U → Prop} : Tries (dropHandlers W n x s) k h ↔ DropHandlersIs W h n x s k := by push_f dropHandlers DropHandlersIs []
/-- If the name is in `existing`: from the place after it to the end of the list, each name that begins with the name and a dot is put at the end of `child_loggers`, and names between that do not begin so are passed over; then the name is taken out of `existing`. -/
def TakeOutIs (h : O → U → Prop) (n : Nat) (ex ch name : O) (s : U) (k : Unit → U → Prop) : Prop :=
  IsIn W h name ex s fun b s => if b = true then
    after i := W.call "_.index(_)" [ex, name]; after i := W.call "_ + _" [i, W.int 1]; after pre := W.call "_ + _" [name, W.s "."]; after c := W.num "len(_)" [pre]; after m := W.num "len(_)" [ex];
    While W h (fun i s k => after b := W.test "_ < _" [i, W.int m]; if b = false then k (.inr ()) s else
      let next (s : U) : Prop := after i := W.call "_ += _" [i, W.int 1]; k (.inl i) s
      Idx W h ex i s fun x s => after x := W.call "_[:_]" [x, W.int c]; after b := W.test "_ == _" [x, pre]; if b = true then Idx W h ex i s fun x s => (then! W.call "_.append(_)" [ch, x]; next s) else next s) n i s
      fun _ s => then! W.call "_.remove(_)" [ex, name]; gives ()
  else gives ()
theorem takeOut_is {h : O → U → Prop} {n : Nat} {ex ch name : O} {s : U} {k : Unit → U → Prop} : Tries (takeOut W n ex ch name s) k h ↔ TakeOutIs W h n ex ch name s k := by push_f takeOut TakeOutIs []
/-- If `handlers` of the section is not empty: `addHandler` with the handler of each name in it, in order -/
def GiveHandlersIs (h : O → U → Prop) (n : Nat) (sect x hs : O) (s : U) (k : Unit → U → Prop) : Prop :=
  Idx W h sect (W.s "handlers") s fun l s => after c := W.num "len(_)" [l]; if c = 0 then gives () else SplitKeysIs W h l s fun l s =>
  Over W h n l () (fun _ hand s k => Idx W h hs hand s fun y s => then! W.call "_.addHandler(_)" [x, y]; gives ()) s k
theorem giveHandlers_is {h : O → U → Prop} {n : Nat} {sect x hs : O} {s : U} {k : Unit → U → Prop} : Tries (giveHandlers W n sect x hs s) k h ↔ GiveHandlersIs W h n sect x hs s k := by push_f giveHandlers GiveHandlersIs [splitKeys_is, ne_eq, ite_not]
/-- `setLevel` with the option `level`, if there is one -/
def GiveLevelIs (h : O → U → Prop) (sect x : O) (s : U) (k : Unit → U → Prop) : Prop :=
  IsIn W h (W.s "level") sect s fun b s => if b = true then Idx W h sect (W.s "level") s fun l s => (then! W.call "_.setLevel(_)" [x, l]; gives ()) else gives ()
theorem giveLevel_is {h : O → U → Prop} {sect x : O} {s : U} {k : Unit → U → Prop} : Tries (giveLevel W sect x s) k h ↔ GiveLevelIs W h sect x s k := by push_f giveLevel GiveLevelIs []
/-- One logger, from the section `logger_<name>`: its real name is `qualname`, and `propagate` is a number, 1 if it is missing. The logger is taken out of the existing ones and its children are noted. Then: the level, if there is one; all its handlers are removed; `propagate`; `disabled` is 0; the handlers of the section. -/
def OneLoggerIs (h : O → U → Prop) (n : Nat) (cp hs ex ch log : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after t := W.call "_ % _" [W.s "logger_%s", log]; Idx W h cp t s fun sect s => Idx W h sect (W.s "qualname") s fun qn s => after p := W.call "_.getint(_, fallback=_)" [sect, W.s "propagate", W.int 1];
  after x := W.call "logging.getLogger(_)" [qn]; TakeOutIs W h n ex ch qn s fun _ s => GiveLevelIs W h sect x s fun _ s => DropHandlersIs W h n x s fun _ s =>
  put "propagate" x p; put "disabled" x (W.int 0); GiveHandlersIs W h n sect x hs s k
theorem oneLogger_is {h : O → U → Prop} {n : Nat} {cp hs ex ch log : O} {s : U} {k : Unit → U → Prop} : Tries (oneLogger W n cp hs ex ch log s) k h ↔ OneLoggerIs W h n cp hs ex ch log s k := by
  push_f oneLogger OneLoggerIs [takeOut_is, giveLevel_is, dropHandlers_is, giveHandlers_is]
/-- The names in `keys` of the section `loggers`, without the first `root`; a list without it is an exception of `remove`. The root logger first, from the section `logger_root`: level, no handlers, the handlers of the section; its `propagate` and `disabled` are not touched. Then the sorted names of the
loggers that exist are taken, before any logger of the configuration is made; each logger of the list is set; and the existing ones that are left get what `_handle_existing_loggers` does with the noted children and the third argument. -/
def InstallLoggersIs (n : Nat) (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (cp, hs, disable) := a
  Idx W h cp (W.s "loggers") s fun x s => Idx W h x (W.s "keys") s fun l s => SplitKeysIs W h l s fun l s => after l := W.call "list(_)" [l]; then! W.call "_.remove(_)" [l, W.s "root"];
  Idx W h cp (W.s "logger_root") s fun sect s => after root := W.call "logging.root" []; GiveLevelIs W h sect root s fun _ s => DropHandlersIs W h n root s fun _ s => GiveHandlersIs W h n sect root hs s fun _ s =>
  LoggerNamesIs W h root s fun ex s => after ch := W.call "[]" []; Over W h n l () (fun _ log s k => OneLoggerIs W h n cp hs ex ch log s k) s fun _ s => then! W.call "_handle_existing_loggers(_, _, _)" [ex, ch, disable]; gives ()
theorem installLoggers_only (n : Nat) : Only (fun a s R => InstallLoggersIs W n a s (Ret R) (Err R)) (installLoggers W n) := by
  same_f InstallLoggersIs installLoggers [splitKeys_is, giveLevel_is, dropHandlers_is, giveHandlers_is, loggerNames_is, oneLogger_is]
/-- The table of handlers by name is emptied, `logging.shutdown` gets a copy of the list of handlers, and then all items of that list, read again, are deleted. After an exception of `shutdown` the list stays. -/
def ClearHandlersIs (_ : Unit) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after d := W.call "logging._handlers" []; then! W.call "_.clear()" [d]; after l := W.call "logging._handlerList" []; after c := W.call "_[:]" [l]; then! W.call "logging.shutdown(_)" [c];
  after l := W.call "logging._handlerList" []; then! W.call "del _[:]" [l]; gives ()
theorem clearHandlers_only : Only (fun a s R => ClearHandlersIs W a s (Ret R) (Err R)) (clearHandlers W) := by same_f ClearHandlersIs clearHandlers []
/-- True if the pattern `IDENTIFIER` matches at the start of the text, else a ValueError with the text; never False -/
def ValidIdentIs (x : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ask b := "IDENTIFIER.match(_)" [x]; if b = false then RaiseF W h "ValueError" "Not a valid Python identifier: %r" x s else gives (W.bool true)
theorem validIdent_only : Only (fun a s R => ValidIdentIs W a s (Ret R) (Err R)) (validIdent W) := by same_f ValidIdentIs validIdent []

/-! ### The containers that convert -/

/-- What the configurator makes of the value; `same` is whether that is the value itself. -/
abbrev Conv (h : O → U → Prop) (self v : O) (s : U) (k : O → U → Prop) : Prop := after c := W.attr "configurator" self; Go h (W.call "_.convert(_)" [c, v]) s k
/-- The value converted by the configurator. If it is another object: with a true `replace` (True if it is left out) it is stored under the key; and if its class is exactly one of the three converting ones, its `parent` and `key` are set, whatever `replace` is. If it is the same object nothing else happens. -/
def ConvertKeyIs (a : O × O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, key, v, replace) := a
  Conv W h self v s fun r s => if W.same v r = false then
    let up (s : U) : Prop := after b := W.test "type(_) in (ConvertingDict, ConvertingList, ConvertingTuple)" [r]; if b = true then (put "parent" r self; put "key" r key; gives r) else gives r
    after b := W.truth (replace.getD (W.bool true)); if b = true then (then! W.call "_[_] = _" [self, key, r]; up s) else up s
  else gives r
theorem convertKey_only : Only (fun a s R => ConvertKeyIs W a s (Ret R) (Err R)) (convertKey W) := by same_f ConvertKeyIs convertKey [isOurs]
/-- The value converted by the configurator. If it is another object of exactly one of the three converting classes, its `parent` is set, and no `key`. Nothing is stored. -/
def ConvertInIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Conv W h a.1 a.2 s fun r s => if W.same a.2 r = false then
    after b := W.test "type(_) in (ConvertingDict, ConvertingList, ConvertingTuple)" [r]; if b = true then (put "parent" r a.1; gives r) else gives r
  else gives r
theorem convertIn_only : Only (fun a s R => ConvertInIs W a s (Ret R) (Err R)) (convertIn W) := by same_f ConvertInIs convertIn [isOurs]
/-- The item of the class above by the key, by the call `t`; then `convert_with_key` with the key and it, so that the converted item is stored -/
def ItemOfIs (t : String) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after v := W.call t [a.1, a.2]; Go h (W.call "_.convert_with_key(_, _)" [a.1, a.2, v]) s k
theorem itemOf_only (t : String) : Only (fun a s R => ItemOfIs W t a s (Ret R) (Err R)) (itemOf W t) := by same_f ItemOfIs itemOf []
/-- `dict.get` with the default (None if none is given); the value, also a default, goes through `convert_with_key` with the key, which may store it. -/
def DictGetIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after v := W.call "dict.get(_, _, _)" [a.1, a.2.1, a.2.2.getD W.none]; Go h (W.call "_.convert_with_key(_, _)" [a.1, a.2.1, v]) s k
theorem dictGet_only : Only (fun a s R => DictGetIs W a s (Ret R) (Err R)) (dictGet W) := by same_f DictGetIs dictGet []
/-- `dict.pop` with the default (None if none is given, so a missing key is no KeyError); the value goes through `convert_with_key` with `replace=False`. -/
def DictPopIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after v := W.call "dict.pop(_, _, _)" [a.1, a.2.1, a.2.2.getD W.none]; Go h (W.call "_.convert_with_key(_, _, replace=_)" [a.1, a.2.1, v, W.bool false]) s k
theorem dictPop_only : Only (fun a s R => DictPopIs W a s (Ret R) (Err R)) (dictPop W) := by same_f DictPopIs dictPop []
/-- `list.pop` at the index (-1 if none is given); the value goes through `convert`. -/
def ListPopIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after v := W.call "list.pop(_, _)" [a.1, a.2.getD (W.int (-1))]; Go h (W.call "_.convert(_)" [a.1, v]) s k
theorem listPop_only : Only (fun a s R => ListPopIs W a s (Ret R) (Err R)) (listPop W) := by same_f ListPopIs listPop []
/-- The item of the tuple; it goes through `convert_with_key` with `replace=False`. -/
def TupleItemIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after v := W.call "tuple.__getitem__(_, _)" [a.1, a.2]; Go h (W.call "_.convert_with_key(_, _, replace=_)" [a.1, a.2, v, W.bool false]) s k
theorem tupleItem_only : Only (fun a s R => TupleItemIs W a s (Ret R) (Err R)) (tupleItem W) := by same_f TupleItemIs tupleItem []

/-! ### BaseConfigurator -/

/-- `config` is a new ConvertingDict with the content of the dict, and its `configurator` is this object. -/
def ConfInitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after c := W.call "ConvertingDict(_)" [a.2]; put "config" a.1 c; after c := W.attr "config" a.1; put "configurator" c a.1; gives ()
theorem confInit_only : Only (fun a s R => ConfInitIs W a s (Ret R) (Err R)) (confInit W) := by same_f ConfInitIs confInit []
/-- As `_resolve`, but each import is a call of `importer` of the object, and an ImportError of the first import, of a later one or of an attribute becomes a ValueError with the text and the error, which is its cause. An AttributeError of an attribute that is still missing after the import goes on as it is. The splitting is outside of that. -/
def ResolveIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, x) := a
  after name := W.call "_.split(_)" [x, W.s "."]; after used := W.call "_.pop(_)" [name, W.int 0];
  let bad := Exc W "ImportError" (fun e s => after a := W.repr x; after b := W.text e; RaiseFrom W h "ValueError" (W.str (cs "Cannot resolve " ++ a ++ cs ": " ++ b)) e s) h
  Go bad (W.call "_.importer(_)" [self, used]) s fun found s =>
  Over W bad n name (used, found) (fun b frag s k =>
    Go bad (W.call "_ + _" [W.s ".", frag]) s fun t s => Go bad (W.call "_ += _" [b.1, t]) s fun u s =>
    AttrOrImportIs W bad (fun x s k => Go bad (W.call "_.importer(_)" [self, x]) s fun _ s => gives ()) b.2 u frag s fun f s => k (u, f) s) s fun r s => gives r.2
theorem resolve_only (n : Nat) : Only (fun a s R => ResolveIs W n a s (Ret R) (Err R)) (resolve W n) := by same_f ResolveIs resolve [attrOrImport_is]
/-- `resolve` of the object with the value -/
def ExtConvertIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "_.resolve(_)" [a.1, a.2]) s k
theorem extConvert_only : Only (fun a s R => ExtConvertIs W a s (Ret R) (Err R)) (extConvert W) := by same_f ExtConvertIs extConvert []
/-- The first group of the match -/
def GroupIs (h : O → U → Prop) (m : O) (s : U) (k : O → U → Prop) : Prop := after g := W.call "_.groups()" [m]; Idx W h g (W.int 0) s k
theorem group_is {h : O → U → Prop} {m : O} {s : U} {k : O → U → Prop} : Tries (group W m s) k h ↔ GroupIs W h m s k := by push_f group GroupIs []
/-- The text after the match -/
def AfterIs (h : O → U → Prop) (rest m : O) (s : U) (k : O → U → Prop) : Prop := after e := W.call "_.end()" [m]; Go h (W.call "_[_:]" [rest, e]) s k
theorem after_is {h : O → U → Prop} {r m : O} {s : U} {k : O → U → Prop} : Tries (after_ W r m s) k h ↔ AfterIs W h r m s k := by push_f after_ AfterIs []
/-- The item of `d` by the text in the brackets. If all of the text is a number (`DIGIT_PATTERN` matches), it is taken as an int, and after a TypeError of that (or of `int`), and no other exception, by the text itself: so a dict with the text as a key but not the int gives a KeyError. -/
def BracketIs (h : O → U → Prop) (self d m : O) (s : U) (k : O → U → Prop) : Prop :=
  GroupIs W h m s fun i s => after p := W.attr "DIGIT_PATTERN" self; ask b := "_.match(_)" [p, i]; if b = false then Idx W h d i s k else
  let bad := Exc W "TypeError" (fun _ s => Idx W h d i s k) h
  Go bad (W.call "int(_)" [i]) s fun n s => Idx W bad d n s k
theorem bracket_is {h : O → U → Prop} {self d m : O} {s : U} {k : O → U → Prop} : Tries (bracket W self d m s) k h ↔ BracketIs W h self d m s k := by push_f bracket BracketIs [group_is]
/-- The word at the start of the value (a ValueError if there is none) is a key of `config` of the object. Then, as long as there is a rest: `.word` gives the item by the word; `[text]` the item by the text or the number; anything else is a ValueError with the value and the rest. The last item is the result. -/
def CfgConvertIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, v) := a
  after p := W.attr "WORD_PATTERN" self; after m := W.call "_.match(_)" [p, v]; if W.isNone m = true then RaiseF W h "ValueError" "Unable to convert %r" v s else
  AfterIs W h v m s fun rest s => after c := W.attr "config" self; GroupIs W h m s fun g s => Idx W h c g s fun d s =>
  While W h (fun b s k => after t := W.truth b.2; if t = false then k (.inr b.1) s else
    let next (d m : O) (s : U) : Prop := after t := W.truth m; if t = true then AfterIs W h b.2 m s fun r s => k (.inl (d, r)) s else
      (after x := W.repr v; after y := W.repr b.2; raises "ValueError" (cs "Unable to convert " ++ x ++ cs " at " ++ y))
    after p := W.attr "DOT_PATTERN" self; after m := W.call "_.match(_)" [p, b.2]; after t := W.truth m; if t = true then GroupIs W h m s fun g s => Idx W h b.1 g s fun d s => next d m s else
    after p := W.attr "INDEX_PATTERN" self; after m := W.call "_.match(_)" [p, b.2]; after t := W.truth m; if t = true then BracketIs W h self b.1 m s fun d s => next d m s else next b.1 m s) n (d, rest) s k
theorem cfgConvert_only (n : Nat) : Only (fun a s R => CfgConvertIs W n a s (Ret R) (Err R)) (cfgConvert W n) := by same_f CfgConvertIs cfgConvert [cfgPass, group_is, after_is, bracket_is]
/-- Whether the value is of the builtin class and not of the converting one; the second is not asked if it is of the converting one. -/
abbrev Plain (h : O → U → Prop) (v : O) (C c : String) (s : U) (k : Bool → U → Prop) : Prop := after b := W.test C [v]; if b = true then k false s else Go h (W.test c [v]) s k
theorem isPlain_is {h : O → U → Prop} {v : O} {C c : String} {s : U} {k : Bool → U → Prop} : Tries (isPlain W v C c s) k h ↔ Plain W h v C c s k := by unfold isPlain; push []
/-- A new converting container from the value, with this object as its `configurator` -/
abbrev Wrap (h : O → U → Prop) (self v : O) (C : String) (s : U) (k : O → U → Prop) : Prop := after x := W.call C [v]; put "configurator" x self; gives x
theorem wrap_is {h : O → U → Prop} {self v : O} {C : String} {s : U} {k : O → U → Prop} : Tries (wrap W self v C s) k h ↔ Wrap W h self v C s k := by unfold wrap; push []
/-- The questions in this order: a dict that does not convert becomes a ConvertingDict; a list a ConvertingList; a tuple without `_fields` a ConvertingTuple. A str that `CONVERT_PATTERN` matches and whose prefix has a true entry in `value_converters`: the method with that name, called with the suffix, gives the result.
Everything else, and a str with an unknown prefix, is given back as it is. -/
def ConvertIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, v) := a
  Plain W h v "isinstance(_, ConvertingDict)" "isinstance(_, dict)" s fun b s => if b = true then Wrap W h self v "ConvertingDict(_)" s k else
  Plain W h v "isinstance(_, ConvertingList)" "isinstance(_, list)" s fun b s => if b = true then Wrap W h self v "ConvertingList(_)" s k else
  let rest (s : U) : Prop :=
    after b := W.test "isinstance(_, str)" [v]; if b = true then
      after p := W.attr "CONVERT_PATTERN" self; after m := W.call "_.match(_)" [p, v]; after b := W.truth m; if b = true then
        after d := W.call "_.groupdict()" [m]; Idx W h d (W.s "prefix") s fun p s => after t := W.attr "value_converters" self; after c := W.call "_.get(_, _)" [t, p, W.none]; after b := W.truth c; if b = true then
          Idx W h d (W.s "suffix") s fun x s => after f := W.call "getattr(_, _)" [self, c]; Go h (W.call "_(_)" [f, x]) s k
        else gives v
      else gives v
    else gives v
  Plain W h v "isinstance(_, ConvertingTuple)" "isinstance(_, tuple)" s fun b s => if b = true then (after b := W.test "hasattr(_, '_fields')" [v]; if b = false then Wrap W h self v "ConvertingTuple(_)" s k else rest s) else rest s
theorem convert_only : Only (fun a s R => ConvertIs W a s (Ret R) (Err R)) (convert W) := by same_f ConvertIs convert [isPlain_is, Plain, wrap_is, Wrap, isPlainTuple, Bool.not_eq_true']
/-- A new dict with the items of the config whose key is not `.`; each other key must be a valid identifier, else the exception of `valid_ident` goes on. -/
def IdentKeysIs (h : O → U → Prop) (n : Nat) (config : O) (s : U) (k : O → U → Prop) : Prop :=
  after d := W.call "{}" []; Over W h n config () (fun _ x s k => after b := W.test "_ != _" [x, W.s "."]; if b = true then
    (ask b := "valid_ident(_)" [x]; if b = true then Idx W h config x s fun v s => (then! W.call "_[_] = _" [d, x, v]; gives ()) else gives ()) else gives ()) s fun _ s => gives d
theorem identKeys_is {h : O → U → Prop} {n : Nat} {c : O} {s : U} {k : O → U → Prop} : Tries (identKeys W n c s) k h ↔ IdentKeysIs W h n c s k := by push_f identKeys IdentKeysIs []
/-- The entry `.` is taken out of the config; if it is true, each of its items is set as an attribute of the object. -/
def GivePropsIs (h : O → U → Prop) (n : Nat) (config x : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after p := W.call "_.pop(_, _)" [config, W.s ".", W.none]; after b := W.truth p; if b = true then
    (after l := W.call "_.items()" [p]; Over W h n l () (fun _ y s k => after q := W.pair y; then! W.call "setattr(_, _, _)" [x, q.1, q.2]; gives ()) s k) else gives ()
theorem giveProps_is {h : O → U → Prop} {n : Nat} {c x : O} {s : U} {k : Unit → U → Prop} : Tries (giveProps W n c x s) k h ↔ GivePropsIs W h n c x s k := by push_f giveProps GivePropsIs []
/-- `()` is taken out of the config: a callable, or what `resolve` of the object gives for it. It is called with all other items but `.` as keywords; the object gets the attributes in `.` and is the result. -/
def CustomIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, config) := a
  let make (c : O) (s : U) : Prop := IdentKeysIs W h n config s fun kw s => after x := W.call "_(**_)" [c, kw]; GivePropsIs W h n config x s fun _ s => gives x
  after c := W.call "_.pop(_)" [config, W.s "()"]; after b := W.test "callable(_)" [c]; if b = false then Go h (W.call "_.resolve(_)" [self, c]) s make else make c s
theorem custom_only (n : Nat) : Only (fun a s R => CustomIs W n a s (Ret R) (Err R)) (custom W n) := by same_f CustomIs custom [identKeys_is, giveProps_is]
/-- A list becomes a new tuple; anything else is given back as it is. -/
def AsTupleIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after b := W.test "isinstance(_, list)" [a.2]; if b = true then Go h (W.call "tuple(_)" [a.2]) s k else gives a.2
theorem asTuple_only : Only (fun a s R => AsTupleIs W a s (Ret R) (Err R)) (asTuple W) := by same_f AsTupleIs asTuple []
end
end PyLean.TextLibs.Lf
