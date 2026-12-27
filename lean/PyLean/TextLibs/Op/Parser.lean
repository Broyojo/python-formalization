import PyLean.TextLibs.Op.Option

/-! Lib/optparse.py:903-1673, CPython 3.15.2: `OptionContainer`, `OptionGroup`, `OptionParser` and the functions of the module -/

namespace PyLean.TextLibs.Op

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- `del o.n` -/
def delAttr (n : String) (o : O) : M U O Unit := do_ W ("del _." ++ n) [o]
/-- `a or b` -/
def orElse (a : O) (b : M U O O) : M U O O := do if (← W.truth a) = true then return a else b
/-- `raise ValueError(text % x)` and the like -/
def raiseF {α : Type} (c t : String) (x : O) : M U O α := do raise (W.exc c [← fmt W t x])

/-- Lib/optparse.py:903-912 -/
def contInit : O × O × O × O → M U O Unit := fun (self, cls, handler, d) => do
  do_ W "_._create_option_list()" [self]
  W.setattr "option_class" self cls
  do_ W "_.set_conflict_handler(_)" [self, handler]
  do_ W "_.set_description(_)" [self, d]
/-- Lib/optparse.py:914-920 -/
def createMappings : O → M U O Unit := fun self => do
  W.setattr "_short_opt" self (← W.call "{}" [])
  W.setattr "_long_opt" self (← W.call "{}" [])
  W.setattr "defaults" self (← W.call "{}" [])
/-- Lib/optparse.py:923-928 -/
def shareMappings : O × O → M U O Unit := fun (self, parser) => do
  W.setattr "_short_opt" self (← W.attr "_short_opt" parser)
  W.setattr "_long_opt" self (← W.attr "_long_opt" parser)
  W.setattr "defaults" self (← W.attr "defaults" parser)
/-- Lib/optparse.py:930-933 -/
def setConflictHandler : O × O → M U O Unit := fun (self, handler) => do
  if (← oneOf W handler ["error", "resolve"]) = false then raiseF W "ValueError" "invalid conflict_resolution value %r" handler else W.setattr "conflict_handler" self handler
/-- Lib/optparse.py:935-936 -/
def setDescription : O × O → M U O Unit := fun (self, d) => W.setattr "description" self d
/-- Lib/optparse.py:938-939 -/
def getDescription : O → M U O O := fun self => W.attr "description" self
/-- Lib/optparse.py:942-946 -/
def contDestroy : O → M U O Unit := fun self => do
  delAttr W "_short_opt" self
  delAttr W "_long_opt" self
  delAttr W "defaults" self
/-- Lib/optparse.py:953-958: the option strings of the list `l` of the option that the mapping `m` has already, each with its option -/
def conflicts (n : Nat) (self option : O) (l m : String) (r : List (O × O)) : M U O (List (O × O)) := do
  over W n (← W.attr l option) r fun r opt => do
    if (← W.test "_ in _" [opt, ← W.attr m self]) = true then return r ++ [(opt, ← W.call "_[_]" [← W.attr m self, opt])] else return r
/-- Lib/optparse.py:969-976: the other option loses the string, and its place in its container if it has no string left. -/
def takeAway (self : O) (x : O × O) : M U O Unit := do
  let (opt, c) := x
  if (← asks W "_.startswith(_)" [opt, W.s "--"]) = true then
    do_ W "_.remove(_)" [← W.attr "_long_opts" c, opt]
    do_ W "del _[_]" [← W.attr "_long_opt" self, opt]
  else
    do_ W "_.remove(_)" [← W.attr "_short_opts" c, opt]
    do_ W "del _[_]" [← W.attr "_short_opt" self, opt]
  let left ← if (← W.truth (← W.attr "_short_opts" c)) = true then pure true else W.truth (← W.attr "_long_opts" c)
  if left = false then do_ W "_.remove(_)" [← W.attr "option_list" (← W.attr "container" c), c]
/-- Lib/optparse.py:951-976 -/
def checkConflict (n : Nat) : O × O → M U O Unit := fun (self, option) => do
  let r ← conflicts W n self option "_short_opts" "_short_opt" []
  let r ← conflicts W n self option "_long_opts" "_long_opt" r
  if r.isEmpty = false then
    let handler ← W.attr "conflict_handler" self
    if (← W.test "_ == _" [handler, W.s "error"]) = true then
      let m ← fmt W "conflicting option string(s): %s" (← join W ", " (W.lst (r.map (·.1))))
      raise (W.exc "OptionConflictError" [m, option])
    else if (← W.test "_ == _" [handler, W.s "resolve"]) = true then eachX (fun _ x => takeAway W self x) r ()
/-- Lib/optparse.py:991-1006 -/
def enter (n : Nat) (self option : O) : M U O O := do
  do_ W "_._check_conflict(_)" [self, option]
  do_ W "_.append(_)" [← W.attr "option_list" self, option]
  W.setattr "container" option self
  over W n (← W.attr "_short_opts" option) () fun _ opt => do do_ W "_[_] = _" [← W.attr "_short_opt" self, opt, option]
  over W n (← W.attr "_long_opts" option) () fun _ opt => do do_ W "_[_] = _" [← W.attr "_long_opt" self, opt, option]
  if W.isNone (← W.attr "dest" option) = false then
    if W.same (← W.attr "default" option) (W.glob "NO_DEFAULT") = false then
      let v ← W.attr "default" option
      let d ← W.attr "defaults" self
      do_ W "_[_] = _" [d, ← W.attr "dest" option, v]
    else
      let x ← W.attr "dest" option
      if (← W.test "_ in _" [x, ← W.attr "defaults" self]) = false then
        let d ← W.attr "defaults" self
        do_ W "_[_] = _" [d, ← W.attr "dest" option, W.none]
  return option
/-- `args[0]` of no arguments -/
def noArg {α : Type} : M U O α := fail W "IndexError" (cs "tuple index out of range")
/-- Lib/optparse.py:978-1006 -/
def addOption (n : Nat) : O × List O × List (O × O) → M U O O := fun (self, args, kw) => do
  match args with
  | [] => noArg W
  | a :: r =>
    if (← W.test "isinstance(_, str)" [a]) = true then enter W n self (← W.callKw (← W.attr "option_class" self) args kw)
    else if r.isEmpty && kw.isEmpty then
      if (← W.test "isinstance(_, Option)" [a]) = false then raiseF W "TypeError" "not an Option instance: %r" a else enter W n self a
    else fail W "TypeError" (cs "invalid arguments")
/-- Lib/optparse.py:1008-1010 -/
def addOptions (n : Nat) : O × O → M U O Unit := fun (self, l) => over W n l () fun _ o => do_ W "_.add_option(_)" [self, o]
/-- Lib/optparse.py:1014-1016 -/
def getOption : O × O → M U O O := fun (self, t) => do
  orElse W (← W.call "_.get(_)" [← W.attr "_short_opt" self, t]) do W.call "_.get(_)" [← W.attr "_long_opt" self, t]
/-- Lib/optparse.py:1018-1020 -/
def hasOption : O × O → M U O O := fun (self, t) => do
  if (← W.test "_ in _" [t, ← W.attr "_short_opt" self]) = true then return W.bool true else return W.bool (← W.test "_ in _" [t, ← W.attr "_long_opt" self])
/-- Lib/optparse.py:1022-1033 -/
def removeOption (n : Nat) : O × O → M U O Unit := fun (self, t) => do
  let o ← W.call "_.get(_)" [← W.attr "_short_opt" self, t]
  let o ← if W.isNone o = true then W.call "_.get(_)" [← W.attr "_long_opt" self, t] else pure o
  if W.isNone o = true then raiseF W "ValueError" "no such option %r" t else
  over W n (← W.attr "_short_opts" o) () fun _ x => do do_ W "del _[_]" [← W.attr "_short_opt" self, x]
  over W n (← W.attr "_long_opts" o) () fun _ x => do do_ W "del _[_]" [← W.attr "_long_opt" self, x]
  do_ W "_.remove(_)" [← W.attr "option_list" (← W.attr "container" o), o]
/-- Lib/optparse.py:1038-1045 -/
def contOptionHelp (n : Nat) : O × O → M U O O := fun (self, f) => do
  if (← W.truth (← W.attr "option_list" self)) = false then return W.s "" else
  let r ← over W n (← W.attr "option_list" self) [] fun r o => do
    if W.same (← W.attr "help" o) (W.glob "SUPPRESS_HELP") = false then return r ++ [← W.call "_.format_option(_)" [f, o]] else return r
  join W "" (W.lst r)
/-- Lib/optparse.py:1047-1048 -/
def contFormatDescription : O × O → M U O O := fun (self, f) => do W.call "_.format_description(_)" [f, ← W.call "_.get_description()" [self]]
/-- Lib/optparse.py:1050-1056 -/
def contFormatHelp : O × O → M U O O := fun (self, f) => do
  let a ← if (← W.truth (← W.attr "description" self)) = true then pure [← W.call "_.format_description(_)" [self, f]] else pure []
  let b ← if (← W.truth (← W.attr "option_list" self)) = true then pure [← W.call "_.format_option_help(_)" [self, f]] else pure []
  join W "\n" (W.lst (a ++ b))

/-- Lib/optparse.py:1061-1065 -/
def groupInit : O × O × O × Option O → M U O Unit := fun (self, parser, title, d) => do
  W.setattr "parser" self parser
  let c ← W.attr "option_class" parser
  do_ W "OptionContainer.__init__(_, _, _, _)" [self, c, ← W.attr "conflict_handler" parser, d.getD W.none]
  W.setattr "title" self title
/-- Lib/optparse.py:1067-1069 -/
def groupCreateList : O → M U O Unit := fun self => do
  W.setattr "option_list" self (← W.call "[]" [])
  do_ W "_._share_option_mappings(_)" [self, ← W.attr "parser" self]
/-- Lib/optparse.py:1071-1072 -/
def setTitle : O × O → M U O Unit := fun (self, t) => W.setattr "title" self t
/-- Lib/optparse.py:1074-1077 -/
def groupDestroy : O → M U O Unit := fun self => do
  do_ W "OptionContainer.destroy(_)" [self]
  delAttr W "option_list" self
/-- Lib/optparse.py:1081-1086 -/
def groupFormatHelp : O × O → M U O O := fun (self, f) => do
  let r ← W.call "_.format_heading(_)" [f, ← W.attr "title" self]
  do_ W "_.indent()" [f]
  let r ← W.call "_ += _" [r, ← W.call "OptionContainer.format_help(_, _)" [self, f]]
  do_ W "_.dedent()" [f]
  return r

/-- The arguments of `OptionParser()`, None for one that is left out -/
structure ParserArgs (O : Type) where
  usage : Option O
  optionList : Option O
  optionClass : Option O
  version : Option O
  conflictHandler : Option O
  description : Option O
  formatter : Option O
  addHelpOption : Option O
  prog : Option O
  epilog : Option O
/-- Lib/optparse.py:1161-1192 -/
def parserInit : O × ParserArgs O → M U O Unit := fun (self, a) => do
  do_ W "OptionContainer.__init__(_, _, _, _)" [self, a.optionClass.getD (W.glob "Option"), a.conflictHandler.getD (W.s "error"), a.description.getD W.none]
  do_ W "_.set_usage(_)" [self, a.usage.getD W.none]
  W.setattr "prog" self (a.prog.getD W.none)
  W.setattr "version" self (a.version.getD W.none)
  W.setattr "allow_interspersed_args" self (W.bool true)
  W.setattr "process_default_values" self (W.bool true)
  let f := a.formatter.getD W.none
  let f ← if W.isNone f = true then W.call "IndentedHelpFormatter()" [] else pure f
  W.setattr "formatter" self f
  do_ W "_.set_parser(_)" [← W.attr "formatter" self, self]
  W.setattr "epilog" self (a.epilog.getD W.none)
  do_ W "_._populate_option_list(_, add_help=_)" [self, a.optionList.getD W.none, a.addHelpOption.getD (W.bool true)]
  do_ W "_._init_parsing_state()" [self]
/-- Lib/optparse.py:1195-1207 -/
def parserDestroy (n : Nat) : O → M U O Unit := fun self => do
  do_ W "OptionContainer.destroy(_)" [self]
  over W n (← W.attr "option_groups" self) () fun _ g => do_ W "_.destroy()" [g]
  delAttr W "option_list" self
  delAttr W "option_groups" self
  delAttr W "formatter" self
/-- Lib/optparse.py:1213-1216 -/
def parserCreateList : O → M U O Unit := fun self => do
  W.setattr "option_list" self (← W.call "[]" [])
  W.setattr "option_groups" self (← W.call "[]" [])
  do_ W "_._create_option_mappings()" [self]
/-- Lib/optparse.py:1218-1221 -/
def addHelp : O → M U O Unit := fun self => do
  do_ W "_.add_option(_, _, action=_, help=_)" [self, W.s "-h", W.s "--help", W.s "help", ← tr W "show this help message and exit"]
/-- Lib/optparse.py:1223-1226 -/
def addVersion : O → M U O Unit := fun self => do
  do_ W "_.add_option(_, action=_, help=_)" [self, W.s "--version", W.s "version", ← tr W "show program's version number and exit"]
/-- Lib/optparse.py:1228-1236 -/
def populate : O × O × Option O → M U O Unit := fun (self, l, help) => do
  if (← W.truth (← W.attr "standard_option_list" self)) = true then do_ W "_.add_options(_)" [self, ← W.attr "standard_option_list" self]
  if (← W.truth l) = true then do_ W "_.add_options(_)" [self, l]
  if (← W.truth (← W.attr "version" self)) = true then do_ W "_._add_version_option()" [self]
  if (← W.truth (help.getD (W.bool true))) = true then do_ W "_._add_help_option()" [self]
/-- Lib/optparse.py:1238-1242 -/
def initParsing : O → M U O Unit := fun self => do
  W.setattr "rargs" self W.none
  W.setattr "largs" self W.none
  W.setattr "values" self W.none
/-- Lib/optparse.py:1247-1256 -/
def setUsage : O × O → M U O Unit := fun (self, u) => do
  if W.isNone u = true then W.setattr "usage" self (← tr W "%prog [options]")
  else if W.same u (W.glob "SUPPRESS_USAGE") = true then W.setattr "usage" self W.none
  else if (← asks W "_.startswith(_)" [← W.call "_.lower()" [u], W.s "usage: "]) = true then W.setattr "usage" self (← W.call "_[_:]" [u, W.int 7])
  else W.setattr "usage" self u
/-- Lib/optparse.py:1258-1264, 1266-1272 -/
def setInterspersed (b : Bool) : O → M U O Unit := fun self => W.setattr "allow_interspersed_args" self (W.bool b)
/-- Lib/optparse.py:1274-1275 -/
def setProcessDefaults : O × O → M U O Unit := fun (self, p) => W.setattr "process_default_values" self p
/-- Lib/optparse.py:1277-1278 -/
def setDefault : O × O × O → M U O Unit := fun (self, d, v) => do do_ W "_[_] = _" [← W.attr "defaults" self, d, v]
/-- Lib/optparse.py:1280-1281. `kwargs` is the dict of the keyword arguments. -/
def setDefaults : O × O → M U O Unit := fun (self, kwargs) => do do_ W "_.update(_)" [← W.attr "defaults" self, kwargs]
/-- Lib/optparse.py:1283-1287 -/
def allOptions (n : Nat) : O → M U O O := fun self => do
  let l ← W.call "_[:]" [← W.attr "option_list" self]
  over W n (← W.attr "option_groups" self) () fun _ g => do do_ W "_.extend(_)" [l, ← W.attr "option_list" g]
  return l
/-- Lib/optparse.py:1289-1301 -/
def defaultValues (n : Nat) : O → M U O O := fun self => do
  if (← W.truth (← W.attr "process_default_values" self)) = false then W.call "Values(_)" [← W.attr "defaults" self] else
  let d ← W.call "_.copy()" [← W.attr "defaults" self]
  over W n (← W.call "_._get_all_options()" [self]) () fun _ o => do
    let v ← W.call "_.get(_)" [d, ← W.attr "dest" o]
    if (← W.test "isinstance(_, str)" [v]) = true then
      let t ← W.call "_.get_opt_string()" [o]
      let v ← W.call "_.check_value(_, _)" [o, t, v]
      do_ W "_[_] = _" [d, ← W.attr "dest" o, v]
  W.call "Values(_)" [d]
/-- Lib/optparse.py:1319-1320 -/
def enterGroup (self g : O) : M U O O := do
  do_ W "_.append(_)" [← W.attr "option_groups" self, g]
  return g
/-- Lib/optparse.py:1306-1320 -/
def addGroup : O × List O × List (O × O) → M U O O := fun (self, args, kw) => do
  match args with
  | [] => noArg W
  | a :: r =>
    if (← W.test "isinstance(_, str)" [a]) = true then enterGroup W self (← W.callKw (W.glob "OptionGroup") (self :: args) kw)
    else if r.isEmpty && kw.isEmpty then
      if (← W.test "isinstance(_, OptionGroup)" [a]) = false then raiseF W "TypeError" "not an OptionGroup instance: %r" a
      else if W.same (← W.attr "parser" a) self = false then fail W "ValueError" (cs "invalid OptionGroup (wrong parser)")
      else enterGroup W self a
    else fail W "TypeError" (cs "invalid arguments")
/-- Lib/optparse.py:1322-1327 -/
def getGroup : O × O → M U O O := fun (self, t) => do
  let o ← orElse W (← W.call "_.get(_)" [← W.attr "_short_opt" self, t]) do W.call "_.get(_)" [← W.attr "_long_opt" self, t]
  if (← W.truth o) = true then
    if W.same (← W.attr "container" o) self = false then W.attr "container" o else return W.none
  else return W.none

/-- Lib/optparse.py:1332-1336 -/
def getArgs : O × O → M U O O := fun (_, args) => if W.isNone args = true then W.call "sys.argv[_:]" [W.int 1] else W.call "_[:]" [args]
/-- Lib/optparse.py:1338-1375 -/
def parseArgs : O × Option O × Option O → M U O O := fun (self, args, values) => do
  let rargs ← W.call "_._get_args(_)" [self, args.getD W.none]
  let values := values.getD W.none
  let values ← if W.isNone values = true then W.call "_.get_default_values()" [self] else pure values
  W.setattr "rargs" self rargs
  let largs ← W.call "[]" []
  W.setattr "largs" self largs
  W.setattr "values" self values
  tryX (do_ W "_._process_args(_, _, _)" [self, largs, rargs, values]) (onAny W ["BadOptionError", "OptionValueError"] fun e => do do_ W "_.error(_)" [self, ← W.call "str(_)" [e]])
  W.call "_.check_values(_, _)" [self, values, ← W.call "_ + _" [largs, rargs]]
/-- Lib/optparse.py:1377-1388 -/
def checkValues : O × O × O → M U O O := fun (_, values, args) => return W.tup [values, args]
/-- Lib/optparse.py:1411: `arg[:1] == "-" and len(arg) > 1` -/
def isShort (arg : O) : M U O Bool := do
  if (← W.test "_ == _" [← W.call "_[:_]" [arg, W.int 1], W.s "-"]) = true then return decide ((← W.num "len(_)" [arg]) > 1) else return false
/-- Lib/optparse.py:1400-1419: one pass; `.inr ()` where the function returns -/
def processArg (self largs rargs values : O) : M U O (Unit ⊕ Unit) := do
  if (← W.truth rargs) = false then return .inr () else
  let arg ← W.call "_[_]" [rargs, W.int 0]
  if (← W.test "_ == _" [arg, W.s "--"]) = true then do_ W "del _[_]" [rargs, W.int 0]; return .inr ()
  else if (← W.test "_ == _" [← W.call "_[_:_]" [arg, W.int 0, W.int 2], W.s "--"]) = true then do_ W "_._process_long_opt(_, _)" [self, rargs, values]; return .inl ()
  else if (← isShort W arg) = true then do_ W "_._process_short_opts(_, _)" [self, rargs, values]; return .inl ()
  else if (← W.truth (← W.attr "allow_interspersed_args" self)) = true then
    do_ W "_.append(_)" [largs, arg]
    do_ W "del _[_]" [rargs, W.int 0]
    return .inl ()
  else return .inr ()
/-- Lib/optparse.py:1390-1419 -/
def processArgs (n : Nat) : O × O × O × O → M U O Unit := fun (self, largs, rargs, values) => whileX W (fun _ => processArg W self largs rargs values) n ()
/-- Lib/optparse.py:1441-1448 -/
def matchLong : O × O → M U O O := fun (self, opt) => do W.call "_match_abbrev(_, _)" [opt, ← W.attr "_long_opt" self]
/-- Lib/optparse.py:1466-1476 and 1504-1514, the same lines twice: the value of an option that takes `nargs` arguments. If `self.error` returns, the value is unbound, and that is an UnboundLocalError where it is used. -/
def values_ (self rargs opt option : O) : M U O (Option O) := do
  let nargs ← W.attr "nargs" option
  let l ← W.num "len(_)" [rargs]
  if (← W.test "_ < _" [W.int l, nargs]) = true then
    let f ← W.call "ngettext(_, _, _)" [W.s "%(option)s option requires %(number)d argument", W.s "%(option)s option requires %(number)d arguments", nargs]
    do_ W "_.error(_)" [self, ← W.call "_ % _" [f, W.clo "{'option': _, 'number': _}" [opt, nargs]]]
    return none
  else if (← W.test "_ == _" [nargs, W.int 1]) = true then return some (← W.call "_.pop(_)" [rargs, W.int 0])
  else
    let v ← W.call "tuple(_)" [← W.call "_[_:_]" [rargs, W.int 0, nargs]]
    do_ W "del _[_:_]" [rargs, W.int 0, nargs]
    return some v
/-- Reading `value` where nothing is bound to it -/
def noValue {α : Type} : M U O α := fail W "UnboundLocalError" (cs "cannot access local variable 'value' where it is not associated with a value")
/-- Lib/optparse.py:1484 and 1519: `option.process(opt, value, values, self)` -/
def giveValue (self option opt values : O) (v : Option O) : M U O Unit :=
  match v with
  | some v => do_ W "_.process(_, _, _, _)" [option, opt, v, values, self]
  | none => noValue W
/-- Lib/optparse.py:1465-1482 -/
def longValue (self rargs opt option : O) (explicit : Bool) : M U O (Option O) := do
  if (← asks W "_.takes_value()" [option]) = true then values_ W self rargs opt option
  else if explicit = true then
    do_ W "_.error(_)" [self, ← W.call "_ % _" [← tr W "%s option does not take a value", opt]]
    return none
  else return some W.none
/-- Lib/optparse.py:1450-1484 -/
def processLong : O × O × O → M U O Unit := fun (self, rargs, values) => do
  let arg ← W.call "_.pop(_)" [rargs, W.int 0]
  let (opt, explicit) ← (do
    if (← W.test "_ in _" [W.s "=", arg]) = true then
      let (opt, next) ← W.pair (← W.call "_.split(_, _)" [arg, W.s "=", W.int 1])
      do_ W "_.insert(_, _)" [rargs, W.int 0, next]
      return (opt, true)
    else return (arg, false))
  let opt ← W.call "_._match_long_opt(_)" [self, opt]
  let option ← W.call "_[_]" [← W.attr "_long_opt" self, opt]
  giveValue W self option opt values (← longValue W self rargs opt option explicit)
/-- Lib/optparse.py:1490-1522: one character. `i` is the place after the one before, `v` what `value` was bound to by an earlier one. `.inr ()` ends the loop. -/
def processChar (self rargs values arg it : O) (b : Int × Option O) : M U O ((Int × Option O) ⊕ Unit) := do
  match ← W.next it with
  | none => return .inr ()
  | some ch =>
    let opt ← W.call "_ + _" [W.s "-", ch]
    let option ← W.call "_.get(_)" [← W.attr "_short_opt" self, opt]
    let i := b.1 + 1
    if (← W.truth option) = false then raise (W.exc "BadOptionError" [opt]) else
    let (stop, v) ← (do
      if (← asks W "_.takes_value()" [option]) = true then
        let more := decide (i < (← W.num "len(_)" [arg]))
        if more = true then do_ W "_.insert(_, _)" [rargs, W.int 0, ← W.call "_[_:]" [arg, W.int i]]
        let v ← values_ W self rargs opt option
        return (more, v.or b.2)
      else return (false, some W.none))
    giveValue W self option opt values v
    if stop = true then return .inr () else return .inl (i, v)
/-- Lib/optparse.py:1486-1522 -/
def processShort (n : Nat) : O × O × O → M U O Unit := fun (self, rargs, values) => do
  let arg ← W.call "_.pop(_)" [rargs, W.int 0]
  let it ← W.call "iter(_)" [← W.call "_[_:]" [arg, W.int 1]]
  whileX W (processChar W self rargs values arg it) n (1, none)

/-- Lib/optparse.py:1527-1531 -/
def progName : O → M U O O := fun self => do
  if (← lacks W "prog" self) = true then W.call "os.path.basename(_)" [← W.call "sys.argv[_]" [W.int 0]] else W.attr "prog" self
/-- Lib/optparse.py:1533-1534 -/
def expandProg : O × O → M U O O := fun (self, t) => do W.call "_.replace(_, _)" [t, W.s "%prog", ← W.call "_.get_prog_name()" [self]]
/-- Lib/optparse.py:1536-1537 -/
def parserDescription : O → M U O O := fun self => do W.call "_.expand_prog_name(_)" [self, ← W.attr "description" self]
/-- Lib/optparse.py:1539-1542 -/
def exit_ : O × Option O × Option O → M U O Unit := fun (_, status, msg) => do
  if (← W.truth (msg.getD W.none)) = true then do_ W "sys.stderr.write(_)" [msg.getD W.none]
  do_ W "sys.exit(_)" [status.getD (W.int 0)]
/-- Lib/optparse.py:1544-1552 -/
def error_ : O × O → M U O Unit := fun (self, msg) => do
  do_ W "_.print_usage(_)" [self, W.glob "sys.stderr"]
  let p ← W.text (← W.call "_.get_prog_name()" [self])
  do_ W "_.exit(_, _)" [self, W.int 2, W.str (p ++ cs ": error: " ++ (← W.text msg) ++ cs "\n")]
/-- Lib/optparse.py:1554-1559 -/
def getUsage : O → M U O O := fun self => do
  if (← W.truth (← W.attr "usage" self)) = true then
    let f ← W.attr "formatter" self
    W.call "_.format_usage(_)" [f, ← W.call "_.expand_prog_name(_)" [self, ← W.attr "usage" self]]
  else return W.s ""
/-- Lib/optparse.py:1561-1571 and 1579-1588: nothing if `self.n` is false, else what the method gives is printed. -/
def printIf (n m : String) : O × Option O → M U O Unit := fun (self, file) => do
  if (← W.truth (← W.attr n self)) = true then do_ W "print(_, file=_)" [← W.call m [self], file.getD W.none]
/-- Lib/optparse.py:1573-1577 -/
def getVersion : O → M U O O := fun self => do
  if (← W.truth (← W.attr "version" self)) = true then W.call "_.expand_prog_name(_)" [self, ← W.attr "version" self] else return W.s ""
/-- `formatter = self.formatter` where None or nothing is given -/
def formatterOf (self : O) (f : Option O) : M U O O := if W.isNone (f.getD W.none) = true then W.attr "formatter" self else pure (f.getD W.none)
/-- Lib/optparse.py:1590-1605 -/
def parserOptionHelp (n : Nat) : O × Option O → M U O O := fun (self, f) => do
  let f ← formatterOf W self f
  do_ W "_.store_option_strings(_)" [f, self]
  let a ← W.call "_.format_heading(_)" [f, ← tr W "Options"]
  do_ W "_.indent()" [f]
  let r ← if (← W.truth (← W.attr "option_list" self)) = true then pure [a, ← W.call "OptionContainer.format_option_help(_, _)" [self, f], W.s "\n"] else pure [a]
  let r ← over W n (← W.attr "option_groups" self) r fun r g => do return r ++ [← W.call "_.format_help(_)" [g, f], W.s "\n"]
  do_ W "_.dedent()" [f]
  join W "" (W.lst r.dropLast)
/-- Lib/optparse.py:1607-1608 -/
def parserEpilog : O × O → M U O O := fun (self, f) => do W.call "_.format_epilog(_)" [f, ← W.attr "epilog" self]
/-- Lib/optparse.py:1610-1620 -/
def parserFormatHelp : O × Option O → M U O O := fun (self, f) => do
  let f ← formatterOf W self f
  let a ← if (← W.truth (← W.attr "usage" self)) = true then pure [← W.call "_ + _" [← W.call "_.get_usage()" [self], W.s "\n"]] else pure []
  let b ← if (← W.truth (← W.attr "description" self)) = true then pure [← W.call "_ + _" [← W.call "_.format_description(_)" [self, f], W.s "\n"]] else pure []
  let c ← W.call "_.format_option_help(_)" [self, f]
  let d ← W.call "_.format_epilog(_)" [self, f]
  join W "" (W.lst (a ++ b ++ [c, d]))
/-- Lib/optparse.py:1622-1630 -/
def printHelp : O × Option O → M U O Unit := fun (self, file) => do
  let file := file.getD W.none
  let file := if W.isNone file = true then W.glob "sys.stdout" else file
  do_ W "_.write(_)" [file, ← W.call "_.format_help()" [self]]

/-- Lib/optparse.py:1650-1657 -/
def onlyOne (t : O) (l : List O) : M U O O :=
  match l with
  | [w] => return w
  | [] => raise (W.exc "BadOptionError" [t])
  | l => do raise (W.exc "AmbiguousOptionError" [t, ← W.call "_.sort()" [W.lst l]])
/-- Lib/optparse.py:1635-1657 -/
def matchAbbrev (n : Nat) : O × O → M U O O := fun (t, m) => do
  if (← W.test "_ in _" [t, m]) = true then return t else
  let l ← over W n (← W.call "_.keys()" [m]) [] fun r w => do if (← asks W "_.startswith(_)" [w, t]) = true then return r ++ [w] else return r
  onlyOne W t l
/-- Lib/optparse.py:1667-1673 -/
def moduleGetattr : O → M U O O := fun name => do
  if (← W.test "_ == _" [name, W.s "__version__"]) = true then
    do_ W "from warnings import _deprecated" []
    do_ W "_deprecated(_, remove=_)" [W.s "__version__", W.tup [W.int 3, W.int 20]]
    return W.s "1.5.3"
  else fail W "AttributeError" (cs "module 'optparse' has no attribute " ++ (← W.repr name))
end
end PyLean.TextLibs.Op
