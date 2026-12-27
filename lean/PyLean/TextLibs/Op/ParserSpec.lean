import PyLean.TextLibs.Op.Parser

/-! What `OptionContainer`, `OptionGroup`, `OptionParser` and the functions of the module of Lib/optparse.py:903-1673 do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Op

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX Tries cs tries_congr)

section
variable {U O : Type} (W : World U O)

/-- The list of options is made, the class of options kept, then the handler and the description are set, each by the method of the object. -/
def ContInitIs (a : O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, cls, handler, d) := a
  then! W.call "_._create_option_list()" [self]; then! W.setattr "option_class" self cls; then! W.call "_.set_conflict_handler(_)" [self, handler]; then! W.call "_.set_description(_)" [self, d]; gives ()
theorem contInit_only : Only (fun a s R => ContInitIs W a s (Ret R) (Err R)) (contInit W) := by same_op ContInitIs contInit []
/-- Three new empty dicts: `_short_opt`, `_long_opt` and `defaults` -/
def CreateMappingsIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after d := W.call "{}" []; then! W.setattr "_short_opt" a d; after d := W.call "{}" []; then! W.setattr "_long_opt" a d; after d := W.call "{}" []; Go h (W.setattr "defaults" a d) s k
theorem createMappings_only : Only (fun a s R => CreateMappingsIs W a s (Ret R) (Err R)) (createMappings W) := by same_op CreateMappingsIs createMappings []
/-- The three dicts of the parser themselves, no copies -/
def ShareMappingsIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after d := W.attr "_short_opt" a.2; then! W.setattr "_short_opt" a.1 d; after d := W.attr "_long_opt" a.2; then! W.setattr "_long_opt" a.1 d; after d := W.attr "defaults" a.2; Go h (W.setattr "defaults" a.1 d) s k
theorem shareMappings_only : Only (fun a s R => ShareMappingsIs W a s (Ret R) (Err R)) (shareMappings W) := by same_op ShareMappingsIs shareMappings []
/-- `error` or `resolve` is kept; another value is a ValueError with its repr, and nothing is set. -/
def SetConflictHandlerIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  OneOf W h a.2 ["error", "resolve"] s fun b s => if b = false then RaiseF W h "ValueError" "invalid conflict_resolution value %r" a.2 s else Go h (W.setattr "conflict_handler" a.1 a.2) s k
theorem setConflictHandler_only : Only (fun a s R => SetConflictHandlerIs W a s (Ret R) (Err R)) (setConflictHandler W) := by same_op SetConflictHandlerIs setConflictHandler [raiseF]
/-- The attribute `n` is the argument itself. -/
def SetsIs (n : String) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Go h (W.setattr n a.1 a.2) s k
theorem setDescription_only : Only (fun a s R => SetsIs W "description" a s (Ret R) (Err R)) (setDescription W) := by same_op SetsIs setDescription []
theorem setTitle_only : Only (fun a s R => SetsIs W "title" a s (Ret R) (Err R)) (setTitle W) := by same_op SetsIs setTitle []
theorem setProcessDefaults_only : Only (fun a s R => SetsIs W "process_default_values" a s (Ret R) (Err R)) (setProcessDefaults W) := by same_op SetsIs setProcessDefaults []
/-- The description as it is -/
def GetDescriptionIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "description" a) s k
theorem getDescription_only : Only (fun a s R => GetDescriptionIs W a s (Ret R) (Err R)) (getDescription W) := by same_op GetDescriptionIs getDescription []
/-- The attributes `_short_opt`, `_long_opt` and `defaults` are deleted, in this order; the first that is not there ends it. -/
def ContDestroyIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "del _._short_opt" [a]; then! W.call "del _._long_opt" [a]; then! W.call "del _.defaults" [a]; gives ()
theorem contDestroy_only : Only (fun a s R => ContDestroyIs W a s (Ret R) (Err R)) (contDestroy W) := by same_op ContDestroyIs contDestroy [delAttr, String.reduceAppend]
/-- The strings of the list `l` of the option that are keys of the mapping `m`, each with the option there, after those of `r` -/
def ConflictsIs (h : O → U → Prop) (n : Nat) (self option : O) (l m : String) (r : List (O × O)) (s : U) (k : List (O × O) → U → Prop) : Prop :=
  after x := W.attr l option; Over W h n x r (fun r x s k => after d := W.attr m self; after b := W.test "_ in _" [x, d]; if b = true then after d := W.attr m self; after c := W.call "_[_]" [d, x]; gives (r ++ [(x, c)]) else gives r) s k
/-- The other option `x.2` loses the string `x.1`: a string that begins with `--` leaves its long strings and then the mapping of these, another one the short ones. If it has no string left then, it leaves the list of its container. -/
def TakeAwayIs (h : O → U → Prop) (self : O) (x : O × O) (s : U) (k : Unit → U → Prop) : Prop :=
  let gone (s : U) : Prop := after c := W.attr "container" x.2; after l := W.attr "option_list" c; then! W.call "_.remove(_)" [l, x.2]; gives ()
  let lose (l m : String) (s : U) : Prop :=
    after y := W.attr l x.2; then! W.call "_.remove(_)" [y, x.1]; after d := W.attr m self; then! W.call "del _[_]" [d, x.1];
    after y := W.attr "_short_opts" x.2; after b := W.truth y; if b = true then gives () else after y := W.attr "_long_opts" x.2; after b := W.truth y; if b = false then gone s else gives ()
  ask b := "_.startswith(_)" [x.1, W.s "--"]; if b = true then lose "_long_opts" "_long_opt" s else lose "_short_opts" "_short_opt" s
/-- First all strings are looked up, the short and then the long ones. None is known: nothing happens. Else with the handler `error` OptionConflictError with all of them joined by `, ` and the option; with `resolve` each is taken away from
the option that had it when it was looked up; with any other handler nothing happens. -/
def CheckConflictIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, option) := a
  ConflictsIs W h n self option "_short_opts" "_short_opt" [] s fun r s => ConflictsIs W h n self option "_long_opts" "_long_opt" r s fun r s =>
  if r.isEmpty = false then
    after x := W.attr "conflict_handler" self; after b := W.test "_ == _" [x, W.s "error"];
    if b = true then after t := join W ", " (W.lst (r.map (·.1))); after m := fmt W "conflicting option string(s): %s" t; h (W.exc "OptionConflictError" [m, option]) s else
    after b := W.test "_ == _" [x, W.s "resolve"]; if b = true then Each (fun _ x s k => TakeAwayIs W h self x s k) r () s k else gives ()
  else gives ()
theorem takeAway_is {h : O → U → Prop} {self : O} {x : O × O} {s : U} {k : Unit → U → Prop} : TakeAwayIs W h self x s k ↔ Tries (takeAway W self x s) k h := by
  unfold TakeAwayIs takeAway; push []; steps
theorem checkConflict_only (n : Nat) : Only (fun a s R => CheckConflictIs W n a s (Ret R) (Err R)) (checkConflict W n) := by
  same_op CheckConflictIs checkConflict [conflicts, ConflictsIs]
  nx; apply over_congr; intro r s; nx; apply over_congr; intro r s
  split
  · nx; nx; split
    · rfl
    · nx; split
      · exact each_step (fun _ _ _ _ => takeAway_is W) fun _ _ => Iff.rfl
      · rfl
  · rfl
/-- The conflicts are checked first; then the option is put at the end of the list, gets this object as its container and is the value of each of its strings, short and then long. An option with a destination gives it a default: its own if
it is not NO_DEFAULT, also where there was one, else None only where there is none. The result is the option. -/
def EnterIs (h : O → U → Prop) (n : Nat) (self option : O) (s : U) (k : O → U → Prop) : Prop :=
  let keep (v : O) (s : U) : Prop := after d := W.attr "defaults" self; after x := W.attr "dest" option; then! W.call "_[_] = _" [d, x, v]; gives option
  let put (m : String) (_ : Unit) (x : O) (s : U) (k : Unit → U → Prop) : Prop := after d := W.attr m self; then! W.call "_[_] = _" [d, x, option]; gives ()
  then! W.call "_._check_conflict(_)" [self, option]; after l := W.attr "option_list" self; then! W.call "_.append(_)" [l, option]; then! W.setattr "container" option self;
  after l := W.attr "_short_opts" option; Over W h n l () (put "_short_opt") s fun _ s =>
  after l := W.attr "_long_opts" option; Over W h n l () (put "_long_opt") s fun _ s =>
  after x := W.attr "dest" option; if W.isNone x = false then
    after v := W.attr "default" option;
    if W.same v (W.glob "NO_DEFAULT") = false then after v := W.attr "default" option; keep v s else
    after x := W.attr "dest" option; after d := W.attr "defaults" self; after b := W.test "_ in _" [x, d]; if b = false then keep W.none s else gives option
  else gives option
/-- A str first: the class of options makes the option from all arguments. One argument and no keywords: the argument itself, which has to be an Option, or TypeError with its repr. Else TypeError `invalid arguments`; no positional argument at
all is an IndexError, also with keywords. -/
def AddOptionIs (n : Nat) (a : O × List O × List (O × O)) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, args, kw) := a
  match args with
  | [] => raises "IndexError" (cs "tuple index out of range")
  | x :: r =>
    after b := W.test "isinstance(_, str)" [x]; if b = true then after c := W.attr "option_class" self; after o := W.callKw c (x :: r) kw; EnterIs W h n self o s k else
    if (r.isEmpty && kw.isEmpty) = true then after b := W.test "isinstance(_, Option)" [x]; if b = false then RaiseF W h "TypeError" "not an Option instance: %r" x s else EnterIs W h n self x s k
    else raises "TypeError" (cs "invalid arguments")
theorem addOption_only (n : Nat) : Only (fun a s R => AddOptionIs W n a s (Ret R) (Err R)) (addOption W n) := by
  same_op AddOptionIs addOption []; rename_i self args kw
  cases args <;> push [noArg, enter, EnterIs, raiseF, ite_true, ite_false, eq_self, Bool.false_eq_true, Bool.true_eq_false, over_is, fmt, RaiseF]
/-- `add_option` with each option; those before the one that fails stay. -/
def AddOptionsIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Over W h n a.2 () (fun _ x s k => then! W.call "_.add_option(_)" [a.1, x]; gives ()) s k
theorem addOptions_only (n : Nat) : Only (fun a s R => AddOptionsIs W n a s (Ret R) (Err R)) (addOptions W n) := by same_op AddOptionsIs addOptions []
/-- What the short strings have for the text if it is true, else what the long ones have, None if nothing -/
def LookupIs (h : O → U → Prop) (self t : O) (s : U) (k : O → U → Prop) : Prop :=
  after d := W.attr "_short_opt" self; after o := W.call "_.get(_)" [d, t]; after b := W.truth o; if b = true then gives o else after d := W.attr "_long_opt" self; Go h (W.call "_.get(_)" [d, t]) s k
def GetOptionIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := LookupIs W h a.1 a.2 s k
theorem getOption_only : Only (fun a s R => GetOptionIs W a s (Ret R) (Err R)) (getOption W) := by same_op GetOptionIs getOption [orElse, LookupIs]
/-- Whether the text is a key of the short strings or else of the long ones -/
def HasOptionIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after d := W.attr "_short_opt" a.1; after b := W.test "_ in _" [a.2, d]; if b = true then gives (W.bool true) else after d := W.attr "_long_opt" a.1; after b := W.test "_ in _" [a.2, d]; gives (W.bool b)
theorem hasOption_only : Only (fun a s R => HasOptionIs W a s (Ret R) (Err R)) (hasOption W) := by same_op HasOptionIs hasOption []
/-- The option of the text, of the short strings or if that is None of the long ones, or ValueError. All its strings leave the two mappings, not only this one, and it leaves the list of its container. -/
def RemoveOptionIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, t) := a
  let drop (m : String) (_ : Unit) (x : O) (s : U) (k : Unit → U → Prop) : Prop := after d := W.attr m self; then! W.call "del _[_]" [d, x]; gives ()
  let gone (o : O) (s : U) : Prop := if W.isNone o = true then RaiseF W h "ValueError" "no such option %r" t s else
    after l := W.attr "_short_opts" o; Over W h n l () (drop "_short_opt") s fun _ s => after l := W.attr "_long_opts" o; Over W h n l () (drop "_long_opt") s fun _ s =>
    after c := W.attr "container" o; after l := W.attr "option_list" c; then! W.call "_.remove(_)" [l, o]; gives ()
  after d := W.attr "_short_opt" self; after o := W.call "_.get(_)" [d, t]; if W.isNone o = true then after d := W.attr "_long_opt" self; after o := W.call "_.get(_)" [d, t]; gone o s else gone o s
theorem removeOption_only (n : Nat) : Only (fun a s R => RemoveOptionIs W n a s (Ret R) (Err R)) (removeOption W n) := by same_op RemoveOptionIs removeOption [raiseF]; steps
/-- '' without options; else what the formatter gives for each option whose help is not SUPPRESS_HELP, put together -/
def ContOptionHelpIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.attr "option_list" a.1; after b := W.truth l; if b = false then gives (W.s "") else
  after l := W.attr "option_list" a.1; Over W h n l [] (fun r x s k => after p := W.attr "help" x; if W.same p (W.glob "SUPPRESS_HELP") = false then after t := W.call "_.format_option(_)" [a.2, x]; gives (r ++ [t]) else gives r) s fun r s =>
  Go h (join W "" (W.lst r)) s k
theorem contOptionHelp_only (n : Nat) : Only (fun a s R => ContOptionHelpIs W n a s (Ret R) (Err R)) (contOptionHelp W n) := by same_op ContOptionHelpIs contOptionHelp []
/-- The formatter's text of what `get_description` gives -/
def ContFormatDescriptionIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after d := W.call "_.get_description()" [a.1]; Go h (W.call "_.format_description(_)" [a.2, d]) s k
theorem contFormatDescription_only : Only (fun a s R => ContFormatDescriptionIs W a s (Ret R) (Err R)) (contFormatDescription W) := by same_op ContFormatDescriptionIs contFormatDescription []
/-- The description, if it is true, and the help of the options, if there are any, joined by a newline -/
def ContFormatHelpIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let options (r : List O) (s : U) : Prop := after l := W.attr "option_list" a.1; after b := W.truth l; if b = true then after t := W.call "_.format_option_help(_)" [a.1, a.2]; Go h (join W "\n" (W.lst (r ++ [t]))) s k else Go h (join W "\n" (W.lst (r ++ []))) s k
  after d := W.attr "description" a.1; after b := W.truth d; if b = true then after t := W.call "_.format_description(_)" [a.1, a.2]; options [t] s else options [] s
theorem contFormatHelp_only : Only (fun a s R => ContFormatHelpIs W a s (Ret R) (Err R)) (contFormatHelp W) := by same_op ContFormatHelpIs contFormatHelp []

/-- The parser is kept first; the container is set up with the class, the handler and the description, None if none is given; then the title is kept. -/
def GroupInitIs (a : O × O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, parser, title, d) := a
  then! W.setattr "parser" self parser; after c := W.attr "option_class" parser; after x := W.attr "conflict_handler" parser; then! W.call "OptionContainer.__init__(_, _, _, _)" [self, c, x, d.getD W.none]; Go h (W.setattr "title" self title) s k
theorem groupInit_only : Only (fun a s R => GroupInitIs W a s (Ret R) (Err R)) (groupInit W) := by same_op GroupInitIs groupInit []
/-- A new empty list, and the mappings of the parser -/
def GroupCreateListIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "[]" []; then! W.setattr "option_list" a l; after p := W.attr "parser" a; then! W.call "_._share_option_mappings(_)" [a, p]; gives ()
theorem groupCreateList_only : Only (fun a s R => GroupCreateListIs W a s (Ret R) (Err R)) (groupCreateList W) := by same_op GroupCreateListIs groupCreateList []
/-- The container is destroyed, then the list is deleted. -/
def GroupDestroyIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "OptionContainer.destroy(_)" [a]; then! W.call "del _.option_list" [a]; gives ()
theorem groupDestroy_only : Only (fun a s R => GroupDestroyIs W a s (Ret R) (Err R)) (groupDestroy W) := by same_op GroupDestroyIs groupDestroy [delAttr, String.reduceAppend]
/-- The heading of the title, and with `+=` the help of the container one indent in. An exception leaves the formatter indented. -/
def GroupFormatHelpIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.attr "title" a.1; after r := W.call "_.format_heading(_)" [a.2, t]; then! W.call "_.indent()" [a.2]; after x := W.call "OptionContainer.format_help(_, _)" [a.1, a.2]; after r := W.call "_ += _" [r, x];
  then! W.call "_.dedent()" [a.2]; gives r
theorem groupFormatHelp_only : Only (fun a s R => GroupFormatHelpIs W a s (Ret R) (Err R)) (groupFormatHelp W) := by same_op GroupFormatHelpIs groupFormatHelp []

/-- The container, the usage, the plain attributes in this order, a new IndentedHelpFormatter if none (or None) is given, which gets to know the parser, the epilog, then the options and the state of the parsing -/
def ParserInitIs (a : O × ParserArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, p) := a
  let rest (f : O) (s : U) : Prop :=
    then! W.setattr "formatter" self f; after f := W.attr "formatter" self; then! W.call "_.set_parser(_)" [f, self]; then! W.setattr "epilog" self (p.epilog.getD W.none);
    then! W.call "_._populate_option_list(_, add_help=_)" [self, p.optionList.getD W.none, p.addHelpOption.getD (W.bool true)]; then! W.call "_._init_parsing_state()" [self]; gives ()
  then! W.call "OptionContainer.__init__(_, _, _, _)" [self, p.optionClass.getD (W.glob "Option"), p.conflictHandler.getD (W.s "error"), p.description.getD W.none];
  then! W.call "_.set_usage(_)" [self, p.usage.getD W.none]; then! W.setattr "prog" self (p.prog.getD W.none); then! W.setattr "version" self (p.version.getD W.none);
  then! W.setattr "allow_interspersed_args" self (W.bool true); then! W.setattr "process_default_values" self (W.bool true);
  if W.isNone (p.formatter.getD W.none) = true then after f := W.call "IndentedHelpFormatter()" []; rest f s else rest (p.formatter.getD W.none) s
theorem parserInit_only : Only (fun a s R => ParserInitIs W a s (Ret R) (Err R)) (parserInit W) := by same_op ParserInitIs parserInit []
/-- The container is destroyed, then each group; then the two lists and the formatter are deleted. -/
def ParserDestroyIs (n : Nat) (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "OptionContainer.destroy(_)" [a]; after g := W.attr "option_groups" a; Over W h n g () (fun _ x s k => then! W.call "_.destroy()" [x]; gives ()) s fun _ s =>
  then! W.call "del _.option_list" [a]; then! W.call "del _.option_groups" [a]; then! W.call "del _.formatter" [a]; gives ()
theorem parserDestroy_only (n : Nat) : Only (fun a s R => ParserDestroyIs W n a s (Ret R) (Err R)) (parserDestroy W n) := by same_op ParserDestroyIs parserDestroy [delAttr, String.reduceAppend]
/-- Two new empty lists, and the mappings -/
def ParserCreateListIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "[]" []; then! W.setattr "option_list" a l; after l := W.call "[]" []; then! W.setattr "option_groups" a l; then! W.call "_._create_option_mappings()" [a]; gives ()
theorem parserCreateList_only : Only (fun a s R => ParserCreateListIs W a s (Ret R) (Err R)) (parserCreateList W) := by same_op ParserCreateListIs parserCreateList []
/-- `add_option('-h', '--help', action='help', help=...)` with the translated help -/
def AddHelpIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after t := tr W "show this help message and exit"; then! W.call "_.add_option(_, _, action=_, help=_)" [a, W.s "-h", W.s "--help", W.s "help", t]; gives ()
theorem addHelp_only : Only (fun a s R => AddHelpIs W a s (Ret R) (Err R)) (addHelp W) := by same_op AddHelpIs addHelp []
/-- `add_option('--version', action='version', help=...)` with the translated help -/
def AddVersionIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after t := tr W "show program's version number and exit"; then! W.call "_.add_option(_, action=_, help=_)" [a, W.s "--version", W.s "version", t]; gives ()
theorem addVersion_only : Only (fun a s R => AddVersionIs W a s (Ret R) (Err R)) (addVersion W) := by same_op AddVersionIs addVersion []
/-- The standard options of the class, the options that are given, the version option if there is a version, the help option if it is wanted; each only if it is true, in this order -/
def PopulateIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, l, help) := a
  let last (s : U) : Prop := after b := W.truth (help.getD (W.bool true)); if b = true then (then! W.call "_._add_help_option()" [self]; gives ()) else gives ()
  let third (s : U) : Prop := after v := W.attr "version" self; after b := W.truth v; if b = true then (then! W.call "_._add_version_option()" [self]; last s) else last s
  let second (s : U) : Prop := after b := W.truth l; if b = true then (then! W.call "_.add_options(_)" [self, l]; third s) else third s
  after x := W.attr "standard_option_list" self; after b := W.truth x; if b = true then after x := W.attr "standard_option_list" self; then! W.call "_.add_options(_)" [self, x]; second s else second s
theorem populate_only : Only (fun a s R => PopulateIs W a s (Ret R) (Err R)) (populate W) := by same_op PopulateIs populate []
/-- `rargs`, `largs` and `values` are None. -/
def InitParsingIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.setattr "rargs" a W.none; then! W.setattr "largs" a W.none; Go h (W.setattr "values" a W.none) s k
theorem initParsing_only : Only (fun a s R => InitParsingIs W a s (Ret R) (Err R)) (initParsing W) := by same_op InitParsingIs initParsing []
/-- None gives the translation of `%prog [options]`, SUPPRESS_USAGE gives None; a usage that begins with `usage: ` in any case loses these 7 characters; any other is kept. -/
def SetUsageIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let put (v : O) (s : U) : Prop := Go h (W.setattr "usage" a.1 v) s k
  if W.isNone a.2 = true then after t := tr W "%prog [options]"; put t s else if W.same a.2 (W.glob "SUPPRESS_USAGE") = true then put W.none s else
  after l := W.call "_.lower()" [a.2]; ask b := "_.startswith(_)" [l, W.s "usage: "]; if b = true then after t := W.call "_[_:]" [a.2, W.int 7]; put t s else put a.2 s
theorem setUsage_only : Only (fun a s R => SetUsageIs W a s (Ret R) (Err R)) (setUsage W) := by same_op SetUsageIs setUsage []
/-- `allow_interspersed_args` is this bool. -/
def SetInterspersedIs (b : Bool) (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Go h (W.setattr "allow_interspersed_args" a (W.bool b)) s k
theorem setInterspersed_only (b : Bool) : Only (fun a s R => SetInterspersedIs W b a s (Ret R) (Err R)) (setInterspersed W b) := by same_op SetInterspersedIs setInterspersed []
/-- `self.defaults[dest] = value` -/
def SetDefaultIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after d := W.attr "defaults" a.1; then! W.call "_[_] = _" [d, a.2.1, a.2.2]; gives ()
theorem setDefault_only : Only (fun a s R => SetDefaultIs W a s (Ret R) (Err R)) (setDefault W) := by same_op SetDefaultIs setDefault []
/-- The defaults are updated with the dict of the keyword arguments. -/
def SetDefaultsIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after d := W.attr "defaults" a.1; then! W.call "_.update(_)" [d, a.2]; gives ()
theorem setDefaults_only : Only (fun a s R => SetDefaultsIs W a s (Ret R) (Err R)) (setDefaults W) := by same_op SetDefaultsIs setDefaults []
/-- A copy of the list of the parser, with the options of each group put at its end -/
def AllOptionsIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.attr "option_list" a; after l := W.call "_[:]" [l]; after g := W.attr "option_groups" a;
  Over W h n g () (fun _ g s k => after x := W.attr "option_list" g; then! W.call "_.extend(_)" [l, x]; gives ()) s fun _ s => gives l
theorem allOptions_only (n : Nat) : Only (fun a s R => AllOptionsIs W n a s (Ret R) (Err R)) (allOptions W n) := by same_op AllOptionsIs allOptions []
/-- Values of the defaults themselves if `process_default_values` is false. Else of a copy in which, for each option, a default that is a str is what the check of the option gives for it with its first string; other defaults stay. -/
def DefaultValuesIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.attr "process_default_values" a; after b := W.truth p; if b = false then after d := W.attr "defaults" a; Go h (W.call "Values(_)" [d]) s k else
  after d := W.attr "defaults" a; after d := W.call "_.copy()" [d]; after l := W.call "_._get_all_options()" [a];
  Over W h n l () (fun _ o s k => after x := W.attr "dest" o; after v := W.call "_.get(_)" [d, x]; after b := W.test "isinstance(_, str)" [v];
    if b = true then after t := W.call "_.get_opt_string()" [o]; after v := W.call "_.check_value(_, _)" [o, t, v]; after x := W.attr "dest" o; then! W.call "_[_] = _" [d, x, v]; gives () else gives ()) s fun _ s =>
  Go h (W.call "Values(_)" [d]) s k
theorem defaultValues_only (n : Nat) : Only (fun a s R => DefaultValuesIs W n a s (Ret R) (Err R)) (defaultValues W n) := by same_op DefaultValuesIs defaultValues []
/-- A str first: a new OptionGroup of the parser with all arguments. One argument and no keywords: the argument itself, which has to be an OptionGroup (TypeError) of this parser (ValueError). Else TypeError; no positional argument is an
IndexError. The group is put at the end of the groups and is the result. -/
def AddGroupIs (a : O × List O × List (O × O)) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, args, kw) := a
  let put (g : O) (s : U) : Prop := after l := W.attr "option_groups" self; then! W.call "_.append(_)" [l, g]; gives g
  match args with
  | [] => raises "IndexError" (cs "tuple index out of range")
  | x :: r =>
    after b := W.test "isinstance(_, str)" [x]; if b = true then after g := W.callKw (W.glob "OptionGroup") (self :: x :: r) kw; put g s else
    if (r.isEmpty && kw.isEmpty) = true then after b := W.test "isinstance(_, OptionGroup)" [x]; if b = false then RaiseF W h "TypeError" "not an OptionGroup instance: %r" x s else
      after p := W.attr "parser" x; if W.same p self = false then raises "ValueError" (cs "invalid OptionGroup (wrong parser)") else put x s
    else raises "TypeError" (cs "invalid arguments")
theorem addGroup_only : Only (fun a s R => AddGroupIs W a s (Ret R) (Err R)) (addGroup W) := by
  same_op AddGroupIs addGroup []; rename_i self args kw
  cases args <;> push [noArg, enterGroup, raiseF, ite_true, ite_false, eq_self, Bool.false_eq_true, Bool.true_eq_false, fmt, RaiseF]
/-- The container of the option of the text; None if there is no option or its container is the parser itself -/
def GetGroupIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  LookupIs W h a.1 a.2 s fun o s => after b := W.truth o; if b = true then after c := W.attr "container" o; if W.same c a.1 = false then Go h (W.attr "container" o) s k else gives W.none else gives W.none
theorem getGroup_only : Only (fun a s R => GetGroupIs W a s (Ret R) (Err R)) (getGroup W) := by same_op GetGroupIs getGroup [orElse, LookupIs]

/-- `sys.argv[1:]` for None, else a copy of the arguments -/
def GetArgsIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := if W.isNone a.2 = true then Go h (W.call "sys.argv[_:]" [W.int 1]) s k else Go h (W.call "_[:]" [a.2]) s k
theorem getArgs_only : Only (fun a s R => GetArgsIs W a s (Ret R) (Err R)) (getArgs W) := by same_op GetArgsIs getArgs []; steps
/-- The arguments are copied and the values are those given or, for None, the defaults. The parser keeps the rest list, a new empty list of what is left over, and the values, and `_process_args` gets the same three objects. A BadOptionError
or OptionValueError of it goes with its text to `error`; if that returns, the parsing goes on to its end. The result is what `check_values` gives for the values and the left-over arguments followed by the rest. -/
def ParseArgsIs (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, args, values) := a
  after rargs := W.call "_._get_args(_)" [self, args.getD W.none];
  let run (values : O) (s : U) : Prop :=
    then! W.setattr "rargs" self rargs; after largs := W.call "[]" []; then! W.setattr "largs" self largs; then! W.setattr "values" self values;
    let done (s : U) : Prop := after l := W.call "_ + _" [largs, rargs]; Go h (W.call "_.check_values(_, _)" [self, values, l]) s k
    Go (ExcAny W ["BadOptionError", "OptionValueError"] (fun e s => after t := W.call "str(_)" [e]; then! W.call "_.error(_)" [self, t]; done s) h) (W.call "_._process_args(_, _, _)" [self, largs, rargs, values]) s fun _ s => done s
  if W.isNone (values.getD W.none) = true then after v := W.call "_.get_default_values()" [self]; run v s else run (values.getD W.none) s
theorem parseArgs_only : Only (fun a s R => ParseArgsIs W a s (Ret R) (Err R)) (parseArgs W) := by same_op ParseArgsIs parseArgs []
/-- The tuple of the two arguments themselves -/
def CheckValuesIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := gives (W.tup [a.2.1, a.2.2])
theorem checkValues_only : Only (fun a s R => CheckValuesIs W a s (Ret R) (Err R)) (checkValues W) := by same_op CheckValuesIs checkValues []
/-- One pass over the rest list. Empty: the end. `--` is taken away, and that is the end. An argument that begins with `--` goes to `_process_long_opt`, one that begins with `-` and is longer than 1 to `_process_short_opts`; both take it from the
list themselves. Any other argument is moved to the left-over ones if interspersed arguments are allowed, asked each time, else it stays and that is the end. -/
def ProcessArgIs (h : O → U → Prop) (self largs rargs values : O) (s : U) (k : Unit ⊕ Unit → U → Prop) : Prop :=
  let other (arg : O) (s : U) : Prop := after i := W.attr "allow_interspersed_args" self; after b := W.truth i;
    if b = true then (then! W.call "_.append(_)" [largs, arg]; then! W.call "del _[_]" [rargs, W.int 0]; gives (.inl ())) else gives (.inr ())
  after b := W.truth rargs; if b = false then gives (.inr ()) else
  after arg := W.call "_[_]" [rargs, W.int 0];
  after b := W.test "_ == _" [arg, W.s "--"]; if b = true then (then! W.call "del _[_]" [rargs, W.int 0]; gives (.inr ())) else
  after x := W.call "_[_:_]" [arg, W.int 0, W.int 2]; after b := W.test "_ == _" [x, W.s "--"]; if b = true then (then! W.call "_._process_long_opt(_, _)" [self, rargs, values]; gives (.inl ())) else
  after x := W.call "_[:_]" [arg, W.int 1]; after b := W.test "_ == _" [x, W.s "-"];
  if b = true then after n := W.num "len(_)" [arg]; if decide (n > 1) = true then (then! W.call "_._process_short_opts(_, _)" [self, rargs, values]; gives (.inl ())) else other arg s
  else other arg s
def ProcessArgsIs (n : Nat) (a : O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := While W h (fun _ s k => ProcessArgIs W h a.1 a.2.1 a.2.2.1 a.2.2.2 s k) n () s k
theorem processArgs_only (n : Nat) : Only (fun a s R => ProcessArgsIs W n a s (Ret R) (Err R)) (processArgs W n) := by
  same_op ProcessArgsIs processArgs []; apply while_iff; intro _ _ _
  unfold ProcessArgIs processArg; push [isShort, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false]
/-- `_match_abbrev` with the mapping of the long strings -/
def MatchLongIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after d := W.attr "_long_opt" a.1; Go h (W.call "_match_abbrev(_, _)" [a.2, d]) s k
theorem matchLong_only : Only (fun a s R => MatchLongIs W a s (Ret R) (Err R)) (matchLong W) := by same_op MatchLongIs matchLong []
/-- The value from the rest list. Fewer than `nargs` arguments: `error` with the translated text for the number, and no value if it returns. For `nargs == 1` the first argument is taken from the list, else the tuple of the first `nargs`. -/
def ValuesIs (h : O → U → Prop) (self rargs opt option : O) (s : U) (k : Option O → U → Prop) : Prop :=
  after m := W.attr "nargs" option; after l := W.num "len(_)" [rargs]; after b := W.test "_ < _" [W.int l, m];
  if b = true then
    after f := W.call "ngettext(_, _, _)" [W.s "%(option)s option requires %(number)d argument", W.s "%(option)s option requires %(number)d arguments", m]; after t := W.call "_ % _" [f, W.clo "{'option': _, 'number': _}" [opt, m]];
    then! W.call "_.error(_)" [self, t]; gives none
  else after b := W.test "_ == _" [m, W.int 1]; if b = true then after v := W.call "_.pop(_)" [rargs, W.int 0]; gives (some v) else
    after v := W.call "_[_:_]" [rargs, W.int 0, m]; after v := W.call "tuple(_)" [v]; then! W.call "del _[_:_]" [rargs, W.int 0, m]; gives (some v)
/-- `process` with the value, or UnboundLocalError if none was bound -/
def GiveIs (h : O → U → Prop) (self option opt values : O) (v : Option O) (s : U) (k : U → Prop) : Prop :=
  match v with
  | some v => Do W h "_.process(_, _, _, _)" [option, opt, v, values, self] s k
  | none => raises "UnboundLocalError" (cs "cannot access local variable 'value' where it is not associated with a value")
/-- The first argument is taken from the list. With `=` in it the part before the first `=` is the name and the part after it is put back as the first argument. The name is completed by `_match_long_opt`, and the option is the one of the
completed name. An option that takes a value gets it from the list; one that takes none gets None, but if there was a `=`, `error` is called, and if that returns UnboundLocalError. -/
def ProcessLongIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, rargs, values) := a
  let found (opt : O) (explicit : Bool) (s : U) : Prop :=
    after opt := W.call "_._match_long_opt(_)" [self, opt]; after d := W.attr "_long_opt" self; after option := W.call "_[_]" [d, opt];
    ask b := "_.takes_value()" [option]; if b = true then ValuesIs W h self rargs opt option s fun v s => GiveIs W h self option opt values v s fun s => gives () else
    if explicit = true then after f := tr W "%s option does not take a value"; after t := W.call "_ % _" [f, opt]; then! W.call "_.error(_)" [self, t]; GiveIs W h self option opt values none s fun s => gives ()
    else GiveIs W h self option opt values (some W.none) s fun s => gives ()
  after arg := W.call "_.pop(_)" [rargs, W.int 0]; after b := W.test "_ in _" [W.s "=", arg];
  if b = true then after x := W.call "_.split(_, _)" [arg, W.s "=", W.int 1]; after x := W.pair x; then! W.call "_.insert(_, _)" [rargs, W.int 0, x.2]; found x.1 true s else found arg false s
theorem processLong_only : Only (fun a s R => ProcessLongIs W a s (Ret R) (Err R)) (processLong W) := by same_op ProcessLongIs processLong [longValue, values_, ValuesIs, GiveIs, giveValue, noValue]
/-- One character of the argument: the option of `-` and the character, or BadOptionError. If the option takes a value, characters that are left become the first argument of the list, and this is the last pass; the value comes from the list.
One that takes none gets None. If `error` returns, the value of the character before is used again, or without one UnboundLocalError. -/
def ProcessCharIs (h : O → U → Prop) (self rargs values arg it : O) (b : Int × Option O) (s : U) (k : (Int × Option O) ⊕ Unit → U → Prop) : Prop :=
  Go h (W.next it) s fun ch s => match ch with
  | none => gives (.inr ())
  | some ch =>
    let give (option opt : O) (stop : Bool) (v : Option O) (s : U) : Prop := GiveIs W h self option opt values v s fun s => if stop = true then gives (.inr ()) else gives (.inl (b.1 + 1, v))
    after opt := W.call "_ + _" [W.s "-", ch]; after d := W.attr "_short_opt" self; after option := W.call "_.get(_)" [d, opt]; after t := W.truth option;
    if t = false then h (W.exc "BadOptionError" [opt]) s else
    ask t := "_.takes_value()" [option];
    if t = true then
      after l := W.num "len(_)" [arg];
      if decide (b.1 + 1 < l) = true then after r := W.call "_[_:]" [arg, W.int (b.1 + 1)]; then! W.call "_.insert(_, _)" [rargs, W.int 0, r]; ValuesIs W h self rargs opt option s fun v s => give option opt true (v.or b.2) s
      else ValuesIs W h self rargs opt option s fun v s => give option opt false (v.or b.2) s
    else give option opt false (some W.none) s
def ProcessShortIs (n : Nat) (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after arg := W.call "_.pop(_)" [a.2.1, W.int 0]; after l := W.call "_[_:]" [arg, W.int 1]; after it := W.call "iter(_)" [l]; While W h (fun b s k => ProcessCharIs W h a.1 a.2.1 a.2.2 arg it b s k) n (1, none) s k
theorem processChar_is {h : O → U → Prop} {self rargs values arg it : O} {b : Int × Option O} {s : U} {k : (Int × Option O) ⊕ Unit → U → Prop} :
    ProcessCharIs W h self rargs values arg it b s k ↔ Tries (processChar W self rargs values arg it b s) k h := by
  unfold ProcessCharIs processChar; push []; nx; rename_i ch _; cases ch
  · push []
  · rcases b with ⟨i, _ | v⟩ <;> push [values_, ValuesIs, GiveIs, giveValue, noValue, Option.none_or, Option.some_or, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true] <;> steps
theorem processShort_only (n : Nat) : Only (fun a s R => ProcessShortIs W n a s (Ret R) (Err R)) (processShort W n) := by
  same_op ProcessShortIs processShort []; nx; nx; nx; apply while_iff; intro b s k; exact processChar_is W

/-- The base name of `sys.argv[0]` for None, else `prog` -/
def ProgNameIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.attr "prog" a; if W.isNone p = true then after x := W.call "sys.argv[_]" [W.int 0]; Go h (W.call "os.path.basename(_)" [x]) s k else Go h (W.attr "prog" a) s k
theorem progName_only : Only (fun a s R => ProgNameIs W a s (Ret R) (Err R)) (progName W) := by same_op ProgNameIs progName [lacks]
/-- The text with the name of the program for each `%prog` -/
def ExpandProgIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after p := W.call "_.get_prog_name()" [a.1]; Go h (W.call "_.replace(_, _)" [a.2, W.s "%prog", p]) s k
theorem expandProg_only : Only (fun a s R => ExpandProgIs W a s (Ret R) (Err R)) (expandProg W) := by same_op ExpandProgIs expandProg []
/-- `expand_prog_name` of the description, also where it is None -/
def ParserDescriptionIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after d := W.attr "description" a; Go h (W.call "_.expand_prog_name(_)" [a, d]) s k
theorem parserDescription_only : Only (fun a s R => ParserDescriptionIs W a s (Ret R) (Err R)) (parserDescription W) := by same_op ParserDescriptionIs parserDescription []
/-- A message that is true is written to `sys.stderr`; then `sys.exit` gets the status, 0 if none is given. -/
def ExitIs (a : O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let leave (s : U) : Prop := then! W.call "sys.exit(_)" [a.2.1.getD (W.int 0)]; gives ()
  after b := W.truth (a.2.2.getD W.none); if b = true then (then! W.call "sys.stderr.write(_)" [a.2.2.getD W.none]; leave s) else leave s
theorem exit_only : Only (fun a s R => ExitIs W a s (Ret R) (Err R)) (exit_ W) := by same_op ExitIs exit_ []
/-- The usage is printed to `sys.stderr`; then `exit` gets 2 and `<name of the program>: error: <msg>` with a newline. -/
def ErrorIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "_.print_usage(_)" [a.1, W.glob "sys.stderr"]; after p := W.call "_.get_prog_name()" [a.1]; after p := W.text p; after m := W.text a.2;
  then! W.call "_.exit(_, _)" [a.1, W.int 2, W.str (p ++ cs ": error: " ++ m ++ cs "\n")]; gives ()
theorem error_only : Only (fun a s R => ErrorIs W a s (Ret R) (Err R)) (error_ W) := by same_op ErrorIs error_ []
/-- The formatter's text of the usage with the name of the program put in; '' for a usage that is false -/
def GetUsageIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after u := W.attr "usage" a; after b := W.truth u; if b = true then after f := W.attr "formatter" a; after u := W.attr "usage" a; after u := W.call "_.expand_prog_name(_)" [a, u]; Go h (W.call "_.format_usage(_)" [f, u]) s k else gives (W.s "")
theorem getUsage_only : Only (fun a s R => GetUsageIs W a s (Ret R) (Err R)) (getUsage W) := by same_op GetUsageIs getUsage []
/-- Nothing if the attribute `n` is false; else what the method `m` gives is printed to the file, None if none is given. -/
def PrintIfIs (n m : String) (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after u := W.attr n a.1; after b := W.truth u; if b = true then after t := W.call m [a.1]; then! W.call "print(_, file=_)" [t, a.2.getD W.none]; gives () else gives ()
theorem printIf_only (n m : String) : Only (fun a s R => PrintIfIs W n m a s (Ret R) (Err R)) (printIf W n m) := by same_op PrintIfIs printIf []
/-- The version with the name of the program put in; '' for a version that is false -/
def GetVersionIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after v := W.attr "version" a; after b := W.truth v; if b = true then after v := W.attr "version" a; Go h (W.call "_.expand_prog_name(_)" [a, v]) s k else gives (W.s "")
theorem getVersion_only : Only (fun a s R => GetVersionIs W a s (Ret R) (Err R)) (getVersion W) := by same_op GetVersionIs getVersion []
/-- The formatter that is given, or that of the parser for None -/
def FormatterIs (h : O → U → Prop) (self : O) (f : Option O) (s : U) (k : O → U → Prop) : Prop := if W.isNone (f.getD W.none) = true then Go h (W.attr "formatter" self) s k else k (f.getD W.none) s
/-- The formatter gets all option strings first. The heading `Options`; one indent in, the options of the parser if there are any and a newline, and for each group its help and a newline; all put together without the last piece: the last
newline, or the heading if there are neither options nor groups. -/
def ParserOptionHelpIs (n : Nat) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  FormatterIs W h a.1 a.2 s fun f s =>
  then! W.call "_.store_option_strings(_)" [f, a.1]; after t := tr W "Options"; after x := W.call "_.format_heading(_)" [f, t]; then! W.call "_.indent()" [f];
  let groups (r : List O) (s : U) : Prop := after g := W.attr "option_groups" a.1; Over W h n g r (fun r g s k => after t := W.call "_.format_help(_)" [g, f]; gives (r ++ [t, W.s "\n"])) s fun r s =>
    then! W.call "_.dedent()" [f]; Go h (join W "" (W.lst r.dropLast)) s k
  after l := W.attr "option_list" a.1; after b := W.truth l; if b = true then after t := W.call "OptionContainer.format_option_help(_, _)" [a.1, f]; groups [x, t, W.s "\n"] s else groups [x] s
theorem parserOptionHelp_only (n : Nat) : Only (fun a s R => ParserOptionHelpIs W n a s (Ret R) (Err R)) (parserOptionHelp W n) := by same_op ParserOptionHelpIs parserOptionHelp [formatterOf, FormatterIs]
/-- The formatter's text of the epilog -/
def ParserEpilogIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after e := W.attr "epilog" a.1; Go h (W.call "_.format_epilog(_)" [a.2, e]) s k
theorem parserEpilog_only : Only (fun a s R => ParserEpilogIs W a s (Ret R) (Err R)) (parserEpilog W) := by same_op ParserEpilogIs parserEpilog []
/-- The usage and a newline if it is true, the description and a newline if it is true, the help of the options, the epilog, put together -/
def ParserFormatHelpIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  FormatterIs W h a.1 a.2 s fun f s =>
  let last (r : List O) (s : U) : Prop := after x := W.call "_.format_option_help(_)" [a.1, f]; after y := W.call "_.format_epilog(_)" [a.1, f]; Go h (join W "" (W.lst (r ++ [x, y]))) s k
  let second (r : List O) (s : U) : Prop := after d := W.attr "description" a.1; after b := W.truth d; if b = true then after t := W.call "_.format_description(_)" [a.1, f]; after t := W.call "_ + _" [t, W.s "\n"]; last (r ++ [t]) s else last (r ++ []) s
  after u := W.attr "usage" a.1; after b := W.truth u; if b = true then after t := W.call "_.get_usage()" [a.1]; after t := W.call "_ + _" [t, W.s "\n"]; second [t] s else second [] s
theorem parserFormatHelp_only : Only (fun a s R => ParserFormatHelpIs W a s (Ret R) (Err R)) (parserFormatHelp W) := by same_op ParserFormatHelpIs parserFormatHelp [formatterOf, FormatterIs]
/-- The help is written to the file; None is `sys.stdout`. -/
def PrintHelpIs (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.call "_.format_help()" [a.1]; then! W.call "_.write(_)" [if W.isNone (a.2.getD W.none) = true then W.glob "sys.stdout" else a.2.getD W.none, t]; gives ()
theorem printHelp_only : Only (fun a s R => PrintHelpIs W a s (Ret R) (Err R)) (printHelp W) := by same_op PrintHelpIs printHelp []

/-- The text itself if it is a key. Else the keys that begin with it: the only one is the result; none is a BadOptionError with the text, more are an AmbiguousOptionError with the text and the sorted keys. -/
def MatchAbbrevIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "_ in _" [a.1, a.2]; if b = true then gives a.1 else
  after l := W.call "_.keys()" [a.2]; Over W h n l [] (fun r x s k => ask b := "_.startswith(_)" [x, a.1]; if b = true then gives (r ++ [x]) else gives r) s fun r s =>
  match r with
  | [] => h (W.exc "BadOptionError" [a.1]) s
  | [x] => gives x
  | x :: y :: r => after l := W.call "_.sort()" [W.lst (x :: y :: r)]; h (W.exc "AmbiguousOptionError" [a.1, l]) s
theorem matchAbbrev_only (n : Nat) : Only (fun a s R => MatchAbbrevIs W n a s (Ret R) (Err R)) (matchAbbrev W n) := by
  same_op MatchAbbrevIs matchAbbrev []; nx; split
  · rfl
  · nx; apply over_congr; intro r s; rcases r with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> push [onlyOne]
/-- For `__version__` the deprecation warning is made and the result is the constant 1.5.3; any other name is an AttributeError with its repr. -/
def ModuleGetattrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "_ == _" [a, W.s "__version__"]; if b = true then (then! W.call "from warnings import _deprecated" []; then! W.call "_deprecated(_, remove=_)" [W.s "__version__", W.tup [W.int 3, W.int 20]]; gives (W.s "1.5.3"))
  else after t := W.repr a; raises "AttributeError" (cs "module 'optparse' has no attribute " ++ t)
theorem moduleGetattr_only : Only (fun a s R => ModuleGetattrIs W a s (Ret R) (Err R)) (moduleGetattr W) := by same_op ModuleGetattrIs moduleGetattr []
end
end PyLean.TextLibs.Op
