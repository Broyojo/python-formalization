import PyLean.TextLibs.Op.Help

/-! What the functions of Lib/optparse.py:71-425 do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Op

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX Tries cs tries_congr)

section
variable {U O : Type} (W : World U O)

/-- `<class name at 0xid: text>`, made by one `%` from the name of the class, the `id` and the object -/
def ReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after c := W.attr "__class__" a; after n := W.attr "__name__" c; after i := W.call "id(_)" [a]; Go h (fmt W "<%s at 0x%x: %s>" (W.tup [n, i, a])) s k
theorem repr_only : Only (fun a s R => ReprIs W a s (Ret R) (Err R)) (repr_ W) := by same_op ReprIs repr_ []
/-- The message is kept in `msg`. -/
def ParseErrorInitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Go h (W.setattr "msg" a.1 a.2) s k
theorem parseErrorInit_only : Only (fun a s R => ParseErrorInitIs W a s (Ret R) (Err R)) (parseErrorInit W) := by same_op ParseErrorInitIs parseErrorInit []
/-- The value of `msg` itself, which need not be a str -/
def ParseErrorStrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "msg" a) s k
theorem parseErrorStr_only : Only (fun a s R => ParseErrorStrIs W a s (Ret R) (Err R)) (parseErrorStr W) := by same_op ParseErrorStrIs parseErrorStr []
/-- `msg` is the message, `option_id` the text of the option at this time. -/
def OptionErrorInitIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.setattr "msg" a.1 a.2.1; after t := W.call "str(_)" [a.2.2]; Go h (W.setattr "option_id" a.1 t) s k
theorem optionErrorInit_only : Only (fun a s R => OptionErrorInitIs W a s (Ret R) (Err R)) (optionErrorInit W) := by same_op OptionErrorInitIs optionErrorInit []
/-- `option <option_id>: <msg>` if `option_id` is true; else the value of `msg` itself -/
def OptionErrorStrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after i := W.attr "option_id" a; after b := W.truth i;
  if b = true then after i := W.attr "option_id" a; after i := W.text i; after m := W.attr "msg" a; after m := W.text m; gives (W.str (cs "option " ++ i ++ cs ": " ++ m))
  else Go h (W.attr "msg" a) s k
theorem optionErrorStr_only : Only (fun a s R => OptionErrorStrIs W a s (Ret R) (Err R)) (optionErrorStr W) := by same_op OptionErrorStrIs optionErrorStr []
/-- Only `opt_str` is set; `msg` is not. -/
def BadOptionInitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Go h (W.setattr "opt_str" a.1 a.2) s k
theorem badOptionInit_only : Only (fun a s R => BadOptionInitIs W a s (Ret R) (Err R)) (badOptionInit W) := by same_op BadOptionInitIs badOptionInit []
/-- The translation of `no such option: %s` with `opt_str` -/
def BadOptionStrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after f := tr W "no such option: %s"; after o := W.attr "opt_str" a; Go h (W.call "_ % _" [f, o]) s k
theorem badOptionStr_only : Only (fun a s R => BadOptionStrIs W a s (Ret R) (Err R)) (badOptionStr W) := by same_op BadOptionStrIs badOptionStr []
/-- BadOptionError sets up its part, then `possibilities` is set. -/
def AmbiguousInitIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "BadOptionError.__init__(_, _)" [a.1, a.2.1]; Go h (W.setattr "possibilities" a.1 a.2.2) s k
theorem ambiguousInit_only : Only (fun a s R => AmbiguousInitIs W a s (Ret R) (Err R)) (ambiguousInit W) := by same_op AmbiguousInitIs ambiguousInit []
/-- The translation of `ambiguous option: %s (%s?)` with `opt_str` and the possibilities joined by `, ` -/
def AmbiguousStrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after f := tr W "ambiguous option: %s (%s?)"; after o := W.attr "opt_str" a; after l := W.attr "possibilities" a; after l := join W ", " l; Go h (W.call "_ % _" [f, W.tup [o, l]]) s k
theorem ambiguousStr_only : Only (fun a s R => AmbiguousStrIs W a s (Ret R) (Err R)) (ambiguousStr W) := by same_op AmbiguousStrIs ambiguousStr []

/-- The width that is given; for None two less than the int of the environment variable COLUMNS, or than 80 if there is none or it is no int. A given width is not made smaller. -/
def WidthIs (w : O) (h : O → U → Prop) (s : U) (k : O → U → Prop) : Prop :=
  let less (w : O) (s : U) : Prop := Go h (W.call "_ -= _" [w, W.int 2]) s k
  let without : O → U → Prop := ExcAny W ["KeyError", "ValueError"] (fun _ s => less (W.int 80) s) h
  if W.isNone w = true then Go without (W.call "os.environ[_]" [W.s "COLUMNS"]) s fun c s => Go without (W.call "int(_)" [c]) s less else k w s
/-- The attributes in the order in which they are set: `help_position` and `max_help_position` are both `min(max_help_position, max(width - 20, indent_increment * 2))`; the rest are constants and the arguments. -/
def HelpInitIs (a : O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, inc, maxPos, width, short) := a
  then! W.setattr "parser" self W.none; then! W.setattr "indent_increment" self inc;
  WidthIs W width h s fun width s =>
  then! W.setattr "width" self width;
  after x := W.call "_ - _" [width, W.int 20]; after y := W.call "_ * _" [inc, W.int 2]; after m := W.call "max(_, _)" [x, y]; after p := W.call "min(_, _)" [maxPos, m];
  then! W.setattr "help_position" self p; then! W.setattr "max_help_position" self p;
  then! W.setattr "current_indent" self (W.int 0); then! W.setattr "level" self (W.int 0); then! W.setattr "help_width" self W.none; then! W.setattr "short_first" self short;
  then! W.setattr "default_tag" self (W.s "%default"); after d := W.call "{}" []; then! W.setattr "option_strings" self d;
  then! W.setattr "_short_opt_fmt" self (W.s "%s %s"); Go h (W.setattr "_long_opt_fmt" self (W.s "%s=%s")) s k
theorem helpInit_only : Only (fun a s R => HelpInitIs W a s (Ret R) (Err R)) (helpInit W) := by same_op HelpInitIs helpInit [WidthIs, widthOf]
/-- The parser is kept. -/
def SetParserIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Go h (W.setattr "parser" a.1 a.2) s k
theorem setParser_only : Only (fun a s R => SetParserIs W a s (Ret R) (Err R)) (setParser W) := by same_op SetParserIs setParser []
/-- For one of the texts of `l` the format `%s<delimiter>%s` is set under the name `n`; for another value ValueError with its repr, and nothing is set. -/
def DelimIs (l : List String) (n t : String) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  OneOf W h a.2 l s fun b s => if b = false then RaiseF W h "ValueError" t a.2 s else
    after x := W.call "_ + _" [W.s "%s", a.2]; after x := W.call "_ + _" [x, W.s "%s"]; Go h (W.setattr n a.1 x) s k
theorem setShortDelim_only : Only (fun a s R => DelimIs W ["", " "] "_short_opt_fmt" "invalid metavar delimiter for short options: %r" a s (Ret R) (Err R)) (setShortDelim W) := by same_op DelimIs setShortDelim []
theorem setLongDelim_only : Only (fun a s R => DelimIs W ["=", " "] "_long_opt_fmt" "invalid metavar delimiter for long options: %r" a s (Ret R) (Err R)) (setLongDelim W) := by same_op DelimIs setLongDelim []
/-- `current_indent` grows by `indent_increment`, then `level` by 1. -/
def IndentIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after c := W.attr "current_indent" a; after i := W.attr "indent_increment" a; after c := W.call "_ += _" [c, i]; then! W.setattr "current_indent" a c;
  after l := W.attr "level" a; after l := W.call "_ += _" [l, W.int 1]; Go h (W.setattr "level" a l) s k
theorem indent_only : Only (fun a s R => IndentIs W a s (Ret R) (Err R)) (indent W) := by same_op IndentIs indent []
/-- `current_indent` shrinks by `indent_increment`; if it is less than 0 then, AssertionError with the smaller value already stored and `level` as it was; else `level` shrinks by 1. -/
def DedentIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after c := W.attr "current_indent" a; after i := W.attr "indent_increment" a; after c := W.call "_ -= _" [c, i]; then! W.setattr "current_indent" a c;
  after c := W.attr "current_indent" a; after b := W.test "_ >= _" [c, W.int 0]; if b = false then raises "AssertionError" (cs "Indent decreased below 0.") else
  after l := W.attr "level" a; after l := W.call "_ -= _" [l, W.int 1]; Go h (W.setattr "level" a l) s k
theorem dedent_only : Only (fun a s R => DedentIs W a s (Ret R) (Err R)) (dedent W) := by same_op DedentIs dedent []
/-- Constant body: NotImplementedError `subclasses must implement`, for all arguments, with nothing looked at and nothing changed -/
def AbstractIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := h (W.exc "NotImplementedError" [W.s "subclasses must implement"]) s
theorem abstract_only : Only (fun a s R => AbstractIs W a s (Ret R) (Err R)) (abstract_ W) := by same_op AbstractIs abstract_ []
/-- `textwrap.fill` with the width `max(width - current_indent, 11)` and `current_indent` spaces before the first line and the others -/
def FormatTextIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "import textwrap" []; after w := W.attr "width" a.1; after c := W.attr "current_indent" a.1; after w := W.call "_ - _" [w, c]; after w := W.call "max(_, _)" [w, W.int 11];
  after c := W.attr "current_indent" a.1; after i := W.call "_ * _" [W.s " ", c]; Go h (W.call "textwrap.fill(_, _, initial_indent=_, subsequent_indent=_)" [a.2, w, i, i]) s k
theorem formatText_only : Only (fun a s R => FormatTextIs W a s (Ret R) (Err R)) (formatText W) := by same_op FormatTextIs formatText []
/-- '' for a false description, else what `_format_text` gives, and a newline -/
def FormatDescriptionIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.truth a.2; if b = true then after t := W.call "_._format_text(_)" [a.1, a.2]; Go h (W.call "_ + _" [t, W.s "\n"]) s k else gives (W.s "")
theorem formatDescription_only : Only (fun a s R => FormatDescriptionIs W a s (Ret R) (Err R)) (formatDescription W) := by same_op FormatDescriptionIs formatDescription []
/-- '' for a false epilog, else a newline, what `_format_text` gives, and a newline -/
def FormatEpilogIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.truth a.2; if b = true then after t := W.call "_._format_text(_)" [a.1, a.2]; after t := W.call "_ + _" [W.s "\n", t]; Go h (W.call "_ + _" [t, W.s "\n"]) s k else gives (W.s "")
theorem formatEpilog_only : Only (fun a s R => FormatEpilogIs W a s (Ret R) (Err R)) (formatEpilog W) := by same_op FormatEpilogIs formatEpilog []
/-- The help as it is if the formatter has no parser or no tag. Else the tag in the help is replaced by the text of the default value of the destination; that of the constant `none` where it has none (NO_DEFAULT) or None. -/
def ExpandDefaultIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, option) := a
  let plain (s : U) : Prop := Go h (W.attr "help" option) s k
  let put (v : O) (s : U) : Prop := after p := W.attr "help" option; after t := W.attr "default_tag" self; after v := W.call "str(_)" [v]; Go h (W.call "_.replace(_, _)" [p, t, v]) s k
  after p := W.attr "parser" self; if W.isNone p = true then plain s else
  after t := W.attr "default_tag" self; after b := W.truth t; if (!b) = true then plain s else
  after p := W.attr "parser" self; after d := W.attr "defaults" p; after x := W.attr "dest" option; after v := W.call "_.get(_)" [d, x];
  if (W.same v (W.glob "NO_DEFAULT") || W.isNone v) = true then after v := W.attr "NO_DEFAULT_VALUE" self; put v s else put v s
theorem expandDefault_only : Only (fun a s R => ExpandDefaultIs W a s (Ret R) (Err R)) (expandDefault W) := by same_op ExpandDefaultIs expandDefault [noExpand]
/-- The first line has the indent and the option strings; with `opt_width = help_position - current_indent - 2`, strings longer than that end the line and the help begins in the column `help_position` of the next, others are padded to
that width and two spaces, and the help goes on at once. The help, if it is true, has its default put in and is wrapped to `help_width`; its lines after the first begin in the column `help_position`, read again for each. An
option without help gets a newline if the first line has none. The first item of the wrapped lines is asked for also where there is none. -/
def FormatOptionIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, option) := a
  let line (opts first : O) (s : U) : Prop :=
    after p := W.attr "help" option; after b := W.truth p;
    if b = true then
      then! W.call "import textwrap" []; after t := W.call "_.expand_default(_)" [self, option]; after w := W.attr "help_width" self; after lines := W.call "textwrap.wrap(_, _)" [t, w];
      after l := W.call "_[_]" [lines, W.int 0]; after l := fmt W "%*s%s\n" (W.tup [first, W.s "", l]); after r := W.call "_[_:]" [lines, W.int 1];
      Over W h n r [] (fun r x s k => after p := W.attr "help_position" self; after l := fmt W "%*s%s\n" (W.tup [p, W.s "", x]); gives (r ++ [l])) s fun r s => Go h (join W "" (W.lst ([opts, l] ++ r))) s k
    else
      after c := W.call "_[_]" [opts, W.int (-1)]; after b := W.test "_ != _" [c, W.s "\n"]; Go h (join W "" (W.lst (if b = true then [opts, W.s "\n"] else [opts]))) s k
  after d := W.attr "option_strings" self; after opts := W.call "_[_]" [d, option];
  after p := W.attr "help_position" self; after c := W.attr "current_indent" self; after w := W.call "_ - _" [p, c]; after w := W.call "_ - _" [w, W.int 2];
  after l := W.num "len(_)" [opts]; after b := W.test "_ < _" [w, W.int l];
  after c := W.attr "current_indent" self;
  if b = true then after o := fmt W "%*s%s\n" (W.tup [c, W.s "", opts]); after p := W.attr "help_position" self; line o p s
  else after o := fmt W "%*s%-*s  " (W.tup [c, W.s "", w, opts]); line o (W.int 0) s
theorem formatOption_only (n : Nat) : Only (fun a s R => FormatOptionIs W n a s (Ret R) (Err R)) (formatOption W n) := by
  same_op FormatOptionIs formatOption [optLine]
  steps
/-- The strings of the option are kept under it, and the maximum is taken with their length and the indent. -/
def StoreOneIs (h : O → U → Prop) (self m opt : O) (s : U) (k : O → U → Prop) : Prop :=
  after t := W.call "_.format_option_strings(_)" [self, opt]; after d := W.attr "option_strings" self; then! W.call "_[_] = _" [d, opt, t];
  after l := W.num "len(_)" [t]; after c := W.attr "current_indent" self; after x := W.call "_ + _" [W.int l, c]; Go h (W.call "max(_, _)" [m, x]) s k
/-- The options of the parser one indent in, those of its groups two; then `help_position` is `min(longest + 2, max_help_position)` and `help_width` is `max(width - help_position, 11)`. -/
def StoreStringsIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, parser) := a
  then! W.call "_.indent()" [self]; after l := W.attr "option_list" parser; Over W h n l (W.int 0) (fun m x s k => StoreOneIs W h self m x s k) s fun m s =>
  then! W.call "_.indent()" [self]; after g := W.attr "option_groups" parser;
  Over W h n g m (fun m g s k => after l := W.attr "option_list" g; Over W h n l m (fun m x s k => StoreOneIs W h self m x s k) s k) s fun m s =>
  then! W.call "_.dedent()" [self]; then! W.call "_.dedent()" [self];
  after x := W.call "_ + _" [m, W.int 2]; after y := W.attr "max_help_position" self; after p := W.call "min(_, _)" [x, y]; then! W.setattr "help_position" self p;
  after w := W.attr "width" self; after p := W.attr "help_position" self; after w := W.call "_ - _" [w, p]; after w := W.call "max(_, _)" [w, W.int 11]; Go h (W.setattr "help_width" self w) s k
theorem storeStrings_only (n : Nat) : Only (fun a s R => StoreStringsIs W n a s (Ret R) (Err R)) (storeStrings W n) := by same_op StoreStringsIs storeStrings [storeOne, StoreOneIs]
/-- Each option string of the list `n`, put with the metavar into the format `f` -/
def WithMetaIs (h : O → U → Prop) (m : Nat) (self option metavar : O) (f n : String) (s : U) (k : O → U → Prop) : Prop :=
  after l := W.attr n option; Over W h m l [] (fun r x s k => after t := W.attr f self; after t := W.call "_ % _" [t, W.tup [x, metavar]]; gives (r ++ [t])) s fun r s => gives (W.lst r)
/-- The short and long strings, or the other way round if `short_first` is false, joined by `, `; for an option that takes a value each with the metavar, or if that is false the destination in upper case. -/
def OptionStringsIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, option) := a
  let both (x y : O) (s : U) : Prop := after f := W.attr "short_first" self; after b := W.truth f;
    if b = true then after l := W.call "_ + _" [x, y]; Go h (join W ", " l) s k else after l := W.call "_ + _" [y, x]; Go h (join W ", " l) s k
  let named (m : O) (s : U) : Prop := WithMetaIs W h n self option m "_short_opt_fmt" "_short_opts" s fun x s => WithMetaIs W h n self option m "_long_opt_fmt" "_long_opts" s fun y s => both x y s
  ask b := "_.takes_value()" [option];
  if b = true then after m := W.attr "metavar" option; after b := W.truth m; if b = true then named m s else after d := W.attr "dest" option; after m := W.call "_.upper()" [d]; named m s
  else after x := W.attr "_short_opts" option; after y := W.attr "_long_opts" option; both x y s
theorem optionStrings_only (n : Nat) : Only (fun a s R => OptionStringsIs W n a s (Ret R) (Err R)) (optionStrings W n) := by same_op OptionStringsIs optionStrings [withMeta, WithMetaIs]
/-- `HelpFormatter.__init__` with the arguments, or the defaults `inc`, 24, None and `short` -/
def SubInitIs (inc short : Int) (a : O × Option O × Option O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "HelpFormatter.__init__(_, _, _, _, _)" [a.1, a.2.1.getD (W.int inc), a.2.2.1.getD (W.int 24), a.2.2.2.1.getD W.none, a.2.2.2.2.getD (W.int short)]; gives ()
theorem indentedInit_only : Only (fun a s R => SubInitIs W 2 1 a s (Ret R) (Err R)) (indentedInit W) := by same_op SubInitIs indentedInit []
theorem titledInit_only : Only (fun a s R => SubInitIs W 0 0 a s (Ret R) (Err R)) (titledInit W) := by same_op SubInitIs titledInit []
/-- The translation of `Usage: %s\n` with the usage -/
def IndentedUsageIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after f := tr W "Usage: %s\n"; Go h (W.call "_ % _" [f, a.2]) s k
theorem indentedUsage_only : Only (fun a s R => IndentedUsageIs W a s (Ret R) (Err R)) (indentedUsage W) := by same_op IndentedUsageIs indentedUsage []
/-- `current_indent` spaces, the heading, a colon and a newline -/
def IndentedHeadingIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after c := W.attr "current_indent" a.1; Go h (fmt W "%*s%s:\n" (W.tup [c, W.s "", a.2])) s k
theorem indentedHeading_only : Only (fun a s R => IndentedHeadingIs W a s (Ret R) (Err R)) (indentedHeading W) := by same_op IndentedHeadingIs indentedHeading []
/-- The heading of the translation of `Usage`, two spaces, the usage and a newline -/
def TitledUsageIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after u := tr W "Usage"; after x := W.call "_.format_heading(_)" [a.1, u]; after x := W.text x; after y := W.text a.2; gives (W.str (x ++ cs "  " ++ y ++ cs "\n"))
theorem titledUsage_only : Only (fun a s R => TitledUsageIs W a s (Ret R) (Err R)) (titledUsage W) := by same_op TitledUsageIs titledUsage []
/-- The heading, a newline, as many times the character `level` of `=-` as the heading is long, and a newline. A level of 2 or more has no character. -/
def TitledHeadingIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.text a.2; after l := W.attr "level" a.1; after c := W.call "_[_]" [W.s "=-", l]; after n := W.num "len(_)" [a.2]; after u := W.call "_ * _" [c, W.int n]; after u := W.text u; gives (W.str (t ++ cs "\n" ++ u ++ cs "\n"))
theorem titledHeading_only : Only (fun a s R => TitledHeadingIs W a s (Ret R) (Err R)) (titledHeading W) := by same_op TitledHeadingIs titledHeading []

/-- `type(val, radix)`: 16 for a text that begins with 0x or 0X; 2 for one with 0b or 0B, without these two characters and with `0` if nothing is left; 8 for one that begins with 0; else 10. The first two characters are asked for once
for each of the two tests. -/
def ParseNumIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (v, type) := a
  let conv (v : O) (radix : Int) (s : U) : Prop := Go h (W.call "_(_, _)" [type, v, W.int radix]) s k
  let start (t : String) (s : U) (k : Bool → U → Prop) : Prop := after x := W.call "_[:_]" [v, W.int 2]; after x := W.call "_.lower()" [x]; Go h (W.test "_ == _" [x, W.s t]) s k
  start "0x" s fun b s => if b = true then conv v 16 s else start "0b" s fun b s =>
  if b = true then after r := W.call "_[_:]" [v, W.int 2]; after b := W.truth r; conv (if b = true then r else W.s "0") 2 s else
  after x := W.call "_[:_]" [v, W.int 1]; after b := W.test "_ == _" [x, W.s "0"]; conv v (if b = true then 8 else 10) s
theorem parseNum_only : Only (fun a s R => ParseNumIs W a s (Ret R) (Err R)) (parseNum W) := by
  same_op ParseNumIs parseNum [begins]; steps
/-- `_parse_num` with `int` -/
def ParseIntIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "_parse_num(_, _)" [a, W.glob "int"]) s k
theorem parseInt_only : Only (fun a s R => ParseIntIs W a s (Ret R) (Err R)) (parseInt W) := by same_op ParseIntIs parseInt []
/-- What the conversion function of the type of the option gives. Only a ValueError of the call itself becomes OptionValueError, with the translation of `option %s: invalid %s value: %r`; a type that is not in the table is a KeyError. -/
def CheckBuiltinIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (option, opt, v) := a
  after t := W.attr "type" option; after x := W.call "_builtin_cvt[_]" [t]; after x := W.pair x;
  Go (Exc W "ValueError" (fun _ s => after f := tr W "option %s: invalid %s value: %r"; after m := W.call "_ % _" [f, W.tup [opt, x.2, v]]; h (W.exc "OptionValueError" [m]) s) h) (W.call "_(_)" [x.1, v]) s k
theorem checkBuiltin_only : Only (fun a s R => CheckBuiltinIs W a s (Ret R) (Err R)) (checkBuiltin W) := by same_op CheckBuiltinIs checkBuiltin []
/-- The value itself if it is in `choices`; else OptionValueError with the reprs of the choices, joined by `, `. -/
def CheckChoiceIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (option, opt, v) := a
  after c := W.attr "choices" option; after b := W.test "_ in _" [v, c]; if b = true then gives v else
  after c := W.attr "choices" option; after l := W.call "map(_, _)" [W.glob "repr", c]; after l := join W ", " l;
  after f := tr W "option %s: invalid choice: %r (choose from %s)"; after m := W.call "_ % _" [f, W.tup [opt, v, l]]; h (W.exc "OptionValueError" [m]) s
theorem checkChoice_only : Only (fun a s R => CheckChoiceIs W a s (Ret R) (Err R)) (checkChoice W) := by same_op CheckChoiceIs checkChoice []
end
end PyLean.TextLibs.Op
