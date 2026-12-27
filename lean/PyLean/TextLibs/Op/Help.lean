import PyLean.TextLibs.Op.Base

/-! Lib/optparse.py:71-426, CPython 3.15.2: the errors, the help formatters and the type functions -/

namespace PyLean.TextLibs.Op

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- Lib/optparse.py:71-72 -/
def repr_ : O → M U O O := fun self => do
  let n ← W.attr "__name__" (← W.attr "__class__" self)
  fmt W "<%s at 0x%x: %s>" (W.tup [n, ← W.call "id(_)" [self], self])
/-- Lib/optparse.py:83-84 -/
def parseErrorInit : O × O → M U O Unit := fun (self, msg) => W.setattr "msg" self msg
/-- Lib/optparse.py:86-87 -/
def parseErrorStr : O → M U O O := fun self => W.attr "msg" self
/-- Lib/optparse.py:96-98 -/
def optionErrorInit : O × O × O → M U O Unit := fun (self, msg, option) => do
  W.setattr "msg" self msg
  W.setattr "option_id" self (← W.call "str(_)" [option])
/-- Lib/optparse.py:100-104 -/
def optionErrorStr : O → M U O O := fun self => do
  if (← W.truth (← W.attr "option_id" self)) = true then
    let i ← W.text (← W.attr "option_id" self)
    return W.str (cs "option " ++ i ++ cs ": " ++ (← W.text (← W.attr "msg" self)))
  else W.attr "msg" self
/-- Lib/optparse.py:121-122 -/
def badOptionInit : O × O → M U O Unit := fun (self, opt) => W.setattr "opt_str" self opt
/-- Lib/optparse.py:124-125 -/
def badOptionStr : O → M U O O := fun self => do W.call "_ % _" [← tr W "no such option: %s", ← W.attr "opt_str" self]
/-- Lib/optparse.py:131-133 -/
def ambiguousInit : O × O × O → M U O Unit := fun (self, opt, l) => do
  do_ W "BadOptionError.__init__(_, _)" [self, opt]
  W.setattr "possibilities" self l
/-- Lib/optparse.py:135-137 -/
def ambiguousStr : O → M U O O := fun self => do
  let f ← tr W "ambiguous option: %s (%s?)"
  let o ← W.attr "opt_str" self
  W.call "_ % _" [f, W.tup [o, ← join W ", " (← W.attr "possibilities" self)]]

/-- Lib/optparse.py:192-197: the width -/
def widthOf (width : O) : M U O O := do
  if W.isNone width = true then
    let w ← tryX (do W.call "int(_)" [← W.call "os.environ[_]" [W.s "COLUMNS"]]) (onAny W ["KeyError", "ValueError"] fun _ => return W.int 80)
    W.call "_ -= _" [w, W.int 2]
  else return width
/-- Lib/optparse.py:185-208 -/
def helpInit : O × O × O × O × O → M U O Unit := fun (self, inc, maxPos, width, short) => do
  W.setattr "parser" self W.none
  W.setattr "indent_increment" self inc
  let width ← widthOf W width
  W.setattr "width" self width
  let a ← W.call "_ - _" [width, W.int 20]
  let m ← W.call "max(_, _)" [a, ← W.call "_ * _" [inc, W.int 2]]
  let p ← W.call "min(_, _)" [maxPos, m]
  W.setattr "help_position" self p
  W.setattr "max_help_position" self p
  W.setattr "current_indent" self (W.int 0)
  W.setattr "level" self (W.int 0)
  W.setattr "help_width" self W.none
  W.setattr "short_first" self short
  W.setattr "default_tag" self (W.s "%default")
  W.setattr "option_strings" self (← W.call "{}" [])
  W.setattr "_short_opt_fmt" self (W.s "%s %s")
  W.setattr "_long_opt_fmt" self (W.s "%s=%s")
/-- Lib/optparse.py:210-211 -/
def setParser : O × O → M U O Unit := fun (self, parser) => W.setattr "parser" self parser
/-- Lib/optparse.py:213-217 -/
def setShortDelim : O × O → M U O Unit := fun (self, d) => do
  if (← oneOf W d ["", " "]) = false then raise (W.exc "ValueError" [← fmt W "invalid metavar delimiter for short options: %r" d]) else
  W.setattr "_short_opt_fmt" self (← W.call "_ + _" [← W.call "_ + _" [W.s "%s", d], W.s "%s"])
/-- Lib/optparse.py:219-223 -/
def setLongDelim : O × O → M U O Unit := fun (self, d) => do
  if (← oneOf W d ["=", " "]) = false then raise (W.exc "ValueError" [← fmt W "invalid metavar delimiter for long options: %r" d]) else
  W.setattr "_long_opt_fmt" self (← W.call "_ + _" [← W.call "_ + _" [W.s "%s", d], W.s "%s"])
/-- Lib/optparse.py:225-227 -/
def indent : O → M U O Unit := fun self => do
  let c ← W.attr "current_indent" self
  W.setattr "current_indent" self (← W.call "_ += _" [c, ← W.attr "indent_increment" self])
  W.setattr "level" self (← W.call "_ += _" [← W.attr "level" self, W.int 1])
/-- Lib/optparse.py:229-232 -/
def dedent : O → M U O Unit := fun self => do
  let c ← W.attr "current_indent" self
  W.setattr "current_indent" self (← W.call "_ -= _" [c, ← W.attr "indent_increment" self])
  if (← W.test "_ >= _" [← W.attr "current_indent" self, W.int 0]) = false then fail W "AssertionError" (cs "Indent decreased below 0.") else
  W.setattr "level" self (← W.call "_ -= _" [← W.attr "level" self, W.int 1])
/-- Lib/optparse.py:234-235, 237-238: the same body twice; the arguments are not looked at. -/
def abstract_ : O × O → M U O O := fun _ => fail W "NotImplementedError" (cs "subclasses must implement")
/-- Lib/optparse.py:240-251 -/
def formatText : O × O → M U O O := fun (self, text) => do
  do_ W "import textwrap" []
  let w ← W.attr "width" self
  let w ← W.call "max(_, _)" [← W.call "_ - _" [w, ← W.attr "current_indent" self], W.int 11]
  let i ← W.call "_ * _" [W.s " ", ← W.attr "current_indent" self]
  W.call "textwrap.fill(_, _, initial_indent=_, subsequent_indent=_)" [text, w, i, i]
/-- Lib/optparse.py:253-257 -/
def formatDescription : O × O → M U O O := fun (self, d) => do
  if (← W.truth d) = true then W.call "_ + _" [← W.call "_._format_text(_)" [self, d], W.s "\n"] else return W.s ""
/-- Lib/optparse.py:259-263 -/
def formatEpilog : O × O → M U O O := fun (self, e) => do
  if (← W.truth e) = true then W.call "_ + _" [← W.call "_ + _" [W.s "\n", ← W.call "_._format_text(_)" [self, e]], W.s "\n"] else return W.s ""
/-- Lib/optparse.py:267: `self.parser is None or not self.default_tag` -/
def noExpand (self : O) : M U O Bool := do
  if W.isNone (← W.attr "parser" self) = true then return true else return !(← W.truth (← W.attr "default_tag" self))
/-- Lib/optparse.py:266-274 -/
def expandDefault : O × O → M U O O := fun (self, option) => do
  if (← noExpand W self) = true then W.attr "help" option else
  let d ← W.attr "defaults" (← W.attr "parser" self)
  let v ← W.call "_.get(_)" [d, ← W.attr "dest" option]
  let v ← if W.same v (W.glob "NO_DEFAULT") || W.isNone v then W.attr "NO_DEFAULT_VALUE" self else pure v
  let h ← W.attr "help" option
  let t ← W.attr "default_tag" self
  W.call "_.replace(_, _)" [h, t, ← W.call "str(_)" [v]]
/-- Lib/optparse.py:292-300: the first line, and the column of the first help line -/
def optLine (self option : O) : M U O (O × O) := do
  let opts ← W.call "_[_]" [← W.attr "option_strings" self, option]
  let p ← W.attr "help_position" self
  let w ← W.call "_ - _" [← W.call "_ - _" [p, ← W.attr "current_indent" self], W.int 2]
  let n ← W.num "len(_)" [opts]
  if (← W.test "_ < _" [w, W.int n]) = true then
    let o ← fmt W "%*s%s\n" (W.tup [← W.attr "current_indent" self, W.s "", opts])
    return (o, ← W.attr "help_position" self)
  else return (← fmt W "%*s%-*s  " (W.tup [← W.attr "current_indent" self, W.s "", w, opts]), W.int 0)
/-- Lib/optparse.py:276-310 -/
def formatOption (n : Nat) : O × O → M U O O := fun (self, option) => do
  let (opts, first) ← optLine W self option
  if (← W.truth (← W.attr "help" option)) = true then
    do_ W "import textwrap" []
    let t ← W.call "_.expand_default(_)" [self, option]
    let lines ← W.call "textwrap.wrap(_, _)" [t, ← W.attr "help_width" self]
    let l ← fmt W "%*s%s\n" (W.tup [first, W.s "", ← W.call "_[_]" [lines, W.int 0]])
    let r ← over W n (← W.call "_[_:]" [lines, W.int 1]) [] fun r x => do return r ++ [← fmt W "%*s%s\n" (W.tup [← W.attr "help_position" self, W.s "", x])]
    join W "" (W.lst ([opts, l] ++ r))
  else if (← W.test "_ != _" [← W.call "_[_]" [opts, W.int (-1)], W.s "\n"]) = true then join W "" (W.lst [opts, W.s "\n"])
  else join W "" (W.lst [opts])
/-- Lib/optparse.py:316-318, 322-324: the strings of one option are stored, and the greatest width so far is the result. -/
def storeOne (self : O) (m opt : O) : M U O O := do
  let t ← W.call "_.format_option_strings(_)" [self, opt]
  do_ W "_[_] = _" [← W.attr "option_strings" self, opt, t]
  let n ← W.num "len(_)" [t]
  W.call "max(_, _)" [m, ← W.call "_ + _" [W.int n, ← W.attr "current_indent" self]]
/-- Lib/optparse.py:312-328 -/
def storeStrings (n : Nat) : O × O → M U O Unit := fun (self, parser) => do
  do_ W "_.indent()" [self]
  let m ← over W n (← W.attr "option_list" parser) (W.int 0) (storeOne W self)
  do_ W "_.indent()" [self]
  let m ← over W n (← W.attr "option_groups" parser) m fun m g => do over W n (← W.attr "option_list" g) m (storeOne W self)
  do_ W "_.dedent()" [self]
  do_ W "_.dedent()" [self]
  let a ← W.call "_ + _" [m, W.int 2]
  W.setattr "help_position" self (← W.call "min(_, _)" [a, ← W.attr "max_help_position" self])
  let w ← W.attr "width" self
  W.setattr "help_width" self (← W.call "max(_, _)" [← W.call "_ - _" [w, ← W.attr "help_position" self], W.int 11])
/-- Lib/optparse.py:334-337: each of the option strings with the metavar -/
def withMeta (k : Nat) (self option metavar : O) (f n : String) : M U O O := do
  return W.lst (← over W k (← W.attr n option) [] fun r x => do return r ++ [← W.call "_ % _" [← W.attr f self, W.tup [x, metavar]]])
/-- Lib/optparse.py:330-347 -/
def optionStrings (n : Nat) : O × O → M U O O := fun (self, option) => do
  let (s, l) ← (do
    if (← asks W "_.takes_value()" [option]) = true then
      let m ← W.attr "metavar" option
      let m ← if (← W.truth m) = true then pure m else W.call "_.upper()" [← W.attr "dest" option]
      let s ← withMeta W n self option m "_short_opt_fmt" "_short_opts"
      return (s, ← withMeta W n self option m "_long_opt_fmt" "_long_opts")
    else
      let s ← W.attr "_short_opts" option
      return (s, ← W.attr "_long_opts" option))
  if (← W.truth (← W.attr "short_first" self)) = true then join W ", " (← W.call "_ + _" [s, l]) else join W ", " (← W.call "_ + _" [l, s])
/-- Lib/optparse.py:353-359 -/
def indentedInit : O × Option O × Option O × Option O × Option O → M U O Unit := fun (self, inc, m, w, s) =>
  do_ W "HelpFormatter.__init__(_, _, _, _, _)" [self, inc.getD (W.int 2), m.getD (W.int 24), w.getD W.none, s.getD (W.int 1)]
/-- Lib/optparse.py:361-362 -/
def indentedUsage : O × O → M U O O := fun (_, usage) => do W.call "_ % _" [← tr W "Usage: %s\n", usage]
/-- Lib/optparse.py:364-365 -/
def indentedHeading : O × O → M U O O := fun (self, h) => do fmt W "%*s%s:\n" (W.tup [← W.attr "current_indent" self, W.s "", h])
/-- Lib/optparse.py:372-378 -/
def titledInit : O × Option O × Option O × Option O × Option O → M U O Unit := fun (self, inc, m, w, s) =>
  do_ W "HelpFormatter.__init__(_, _, _, _, _)" [self, inc.getD (W.int 0), m.getD (W.int 24), w.getD W.none, s.getD (W.int 0)]
/-- Lib/optparse.py:380-381 -/
def titledUsage : O × O → M U O O := fun (self, usage) => do
  let h ← W.text (← W.call "_.format_heading(_)" [self, ← tr W "Usage"])
  return W.str (h ++ cs "  " ++ (← W.text usage) ++ cs "\n")
/-- Lib/optparse.py:383-384 -/
def titledHeading : O × O → M U O O := fun (self, h) => do
  let t ← W.text h
  let c ← W.call "_[_]" [W.s "=-", ← W.attr "level" self]
  let u ← W.text (← W.call "_ * _" [c, W.int (← W.num "len(_)" [h])])
  return W.str (t ++ cs "\n" ++ u ++ cs "\n")

/-- `val[:2].lower() == t` -/
def begins (v : O) (t : String) : M U O Bool := do W.test "_ == _" [← W.call "_.lower()" [← W.call "_[:_]" [v, W.int 2]], W.s t]
/-- Lib/optparse.py:387-399 -/
def parseNum : O × O → M U O O := fun (v, type) => do
  if (← begins W v "0x") = true then W.call "_(_, _)" [type, v, W.int 16]
  else if (← begins W v "0b") = true then
    let r ← W.call "_[_:]" [v, W.int 2]
    W.call "_(_, _)" [type, if (← W.truth r) = true then r else W.s "0", W.int 2]
  else if (← W.test "_ == _" [← W.call "_[:_]" [v, W.int 1], W.s "0"]) = true then W.call "_(_, _)" [type, v, W.int 8]
  else W.call "_(_, _)" [type, v, W.int 10]
/-- Lib/optparse.py:401-402 -/
def parseInt : O → M U O O := fun v => W.call "_parse_num(_, _)" [v, W.glob "int"]
/-- Lib/optparse.py:411-417 -/
def checkBuiltin : O × O × O → M U O O := fun (option, opt, v) => do
  let (cvt, what) ← W.pair (← W.call "_builtin_cvt[_]" [← W.attr "type" option])
  tryX (W.call "_(_)" [cvt, v]) (on W "ValueError" fun _ => do
    raise (W.exc "OptionValueError" [← W.call "_ % _" [← tr W "option %s: invalid %s value: %r", W.tup [opt, what, v]]]))
/-- Lib/optparse.py:419-426 -/
def checkChoice : O × O × O → M U O O := fun (option, opt, v) => do
  if (← W.test "_ in _" [v, ← W.attr "choices" option]) = true then return v else
  let l ← join W ", " (← W.call "map(_, _)" [W.glob "repr", ← W.attr "choices" option])
  raise (W.exc "OptionValueError" [← W.call "_ % _" [← tr W "option %s: invalid choice: %r (choose from %s)", W.tup [opt, v, l]]])
end
end PyLean.TextLibs.Op
