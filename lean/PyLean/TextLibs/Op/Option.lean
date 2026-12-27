import PyLean.TextLibs.Op.Help

/-! Lib/optparse.py:547-868, CPython 3.15.2: `Option` and `Values` -/

namespace PyLean.TextLibs.Op

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- `raise OptionError(m, self)` -/
def bad_ {α : Type} (self m : O) : M U O α := raise (W.exc "OptionError" [m, self])
/-- `raise OptionError(text % x, self)` -/
def badF {α : Type} (self : O) (t : String) (x : O) : M U O α := do bad_ W self (← fmt W t x)
/-- `self.n is None` -/
def lacks (n : String) (o : O) : M U O Bool := do return W.isNone (← W.attr n o)

/-- Lib/optparse.py:547-564. `attrs` is the dict of the keyword arguments. -/
def optInit (n : Nat) : O × List O × O → M U O Unit := fun (self, opts, attrs) => do
  W.setattr "_short_opts" self (← W.call "[]" [])
  W.setattr "_long_opts" self (← W.call "[]" [])
  let opts ← W.call "_._check_opt_strings(_)" [self, W.tup opts]
  do_ W "_._set_opt_strings(_)" [self, opts]
  do_ W "_._set_attrs(_)" [self, attrs]
  over W n (← W.attr "CHECK_METHODS" self) () fun _ c => do_ W "_(_)" [c, self]
/-- Lib/optparse.py:566-573 -/
def checkOptStrings (n : Nat) : O × O → M U O O := fun (_, opts) => do
  let l ← over W n opts [] fun r o => do if (← W.truth o) = true then return r ++ [o] else return r
  if l.isEmpty = true then fail W "TypeError" (cs "at least one option string must be supplied") else return W.lst l
/-- Lib/optparse.py:582: `opt[0] == "-" and opt[1] != "-"` -/
def shortOk (opt : O) : M U O Bool := do
  if (← W.test "_ == _" [← W.call "_[_]" [opt, W.int 0], W.s "-"]) = true then W.test "_ != _" [← W.call "_[_]" [opt, W.int 1], W.s "-"] else return false
/-- Lib/optparse.py:589: `opt[0:2] == "--" and opt[2] != "-"` -/
def longOk (opt : O) : M U O Bool := do
  if (← W.test "_ == _" [← W.call "_[_:_]" [opt, W.int 0, W.int 2], W.s "--"]) = true then W.test "_ != _" [← W.call "_[_]" [opt, W.int 2], W.s "-"] else return false
/-- Lib/optparse.py:577-594 -/
def setOptString (self opt : O) : M U O Unit := do
  if (← W.num "len(_)" [opt]) < 2 then badF W self "invalid option string %r: must be at least two characters long" opt
  else if (← W.num "len(_)" [opt]) = 2 then
    if (← shortOk W opt) = false then badF W self "invalid short option string %r: must be of the form -x, (x any non-dash char)" opt else
    do_ W "_.append(_)" [← W.attr "_short_opts" self, opt]
  else
    if (← longOk W opt) = false then badF W self "invalid long option string %r: must start with --, followed by non-dash" opt else
    do_ W "_.append(_)" [← W.attr "_long_opts" self, opt]
/-- Lib/optparse.py:575-594 -/
def setOptStrings (n : Nat) : O × O → M U O Unit := fun (self, opts) => over W n opts () fun _ opt => setOptString W self opt
/-- Lib/optparse.py:598-605 -/
def setAttr (self attrs attr : O) : M U O Unit := do
  if (← W.test "_ in _" [attr, attrs]) = true then
    do_ W "setattr(_, _, _)" [self, attr, ← W.call "_[_]" [attrs, attr]]
    do_ W "del _[_]" [attrs, attr]
  else if (← W.test "_ == _" [attr, W.s "default"]) = true then do_ W "setattr(_, _, _)" [self, attr, W.glob "NO_DEFAULT"]
  else do_ W "setattr(_, _, _)" [self, attr, W.none]
/-- Lib/optparse.py:596-610 -/
def setAttrs (n : Nat) : O × O → M U O Unit := fun (self, attrs) => do
  over W n (← W.attr "ATTRS" self) () fun _ a => setAttr W self attrs a
  if (← W.truth attrs) = true then
    let l ← W.call "sorted(_)" [← W.call "_.keys()" [attrs]]
    badF W self "invalid keyword arguments: %s" (← join W ", " l)
/-- Lib/optparse.py:615-619 -/
def checkAction : O → M U O Unit := fun self => do
  if (← lacks W "action" self) = true then W.setattr "action" self (W.s "store")
  else
    let a ← W.attr "action" self
    if (← W.test "_ in _" [a, ← W.attr "ACTIONS" self]) = false then badF W self "invalid action: %r" (← W.attr "action" self)
/-- Lib/optparse.py:633-643 -/
def checkGivenType (self : O) : M U O Unit := do
  if (← W.test "isinstance(_, type)" [← W.attr "type" self]) = true then W.setattr "type" self (← W.attr "__name__" (← W.attr "type" self))
  if (← W.test "_ == _" [← W.attr "type" self, W.s "str"]) = true then W.setattr "type" self (W.s "string")
  let t ← W.attr "type" self
  if (← W.test "_ in _" [t, ← W.attr "TYPES" self]) = false then badF W self "invalid option type: %r" (← W.attr "type" self) else
  let a ← W.attr "action" self
  if (← W.test "_ in _" [a, ← W.attr "TYPED_ACTIONS" self]) = false then badF W self "must not supply a type for action %r" (← W.attr "action" self)
/-- Lib/optparse.py:621-643 -/
def checkType : O → M U O Unit := fun self => do
  if (← lacks W "type" self) = true then
    let a ← W.attr "action" self
    if (← W.test "_ in _" [a, ← W.attr "ALWAYS_TYPED_ACTIONS" self]) = true then
      if (← lacks W "choices" self) = false then W.setattr "type" self (W.s "choice") else W.setattr "type" self (W.s "string")
  else checkGivenType W self
/-- Lib/optparse.py:645-656 -/
def checkChoiceAttr : O → M U O Unit := fun self => do
  if (← W.test "_ == _" [← W.attr "type" self, W.s "choice"]) = true then
    if (← lacks W "choices" self) = true then bad_ W self (W.s "must supply a list of choices for type 'choice'")
    else if (← W.test "isinstance(_, (tuple, list))" [← W.attr "choices" self]) = false then
      let t ← W.call "str(_)" [← W.call "type(_)" [← W.attr "choices" self]]
      badF W self "choices must be a list of strings ('%s' supplied)" (← W.call "_[_]" [← W.call "_.split(_)" [t, W.s "'"], W.int 1])
  else if (← lacks W "choices" self) = false then badF W self "must not supply choices for type %r" (← W.attr "type" self)
/-- Lib/optparse.py:661-662 -/
def wantsDest (self : O) : M U O Bool := do
  let a ← W.attr "action" self
  if (← W.test "_ in _" [a, ← W.attr "STORE_ACTIONS" self]) = true then return true else return !(← lacks W "type" self)
/-- Lib/optparse.py:658-671 -/
def checkDest : O → M U O Unit := fun self => do
  let t ← wantsDest W self
  if (← lacks W "dest" self) = true then
    if t = true then
      if (← W.truth (← W.attr "_long_opts" self)) = true then
        let o ← W.call "_[_]" [← W.attr "_long_opts" self, W.int 0]
        W.setattr "dest" self (← W.call "_.replace(_, _)" [← W.call "_[_:]" [o, W.int 2], W.s "-", W.s "_"])
      else W.setattr "dest" self (← W.call "_[_]" [← W.call "_[_]" [← W.attr "_short_opts" self, W.int 0], W.int 1])
/-- Lib/optparse.py:673-677 -/
def checkConst : O → M U O Unit := fun self => do
  let a ← W.attr "action" self
  if (← W.test "_ in _" [a, ← W.attr "CONST_ACTIONS" self]) = false then
    if (← lacks W "const" self) = false then badF W self "'const' must not be supplied for action %r" (← W.attr "action" self)
/-- Lib/optparse.py:679-686 -/
def checkNargs : O → M U O Unit := fun self => do
  let a ← W.attr "action" self
  if (← W.test "_ in _" [a, ← W.attr "TYPED_ACTIONS" self]) = true then
    if (← lacks W "nargs" self) = true then W.setattr "nargs" self (W.int 1)
  else if (← lacks W "nargs" self) = false then badF W self "'nargs' must not be supplied for action %r" (← W.attr "action" self)
/-- `self.n is not None and not isinstance(self.n, c)` -/
def notA (self : O) (n c : String) : M U O Bool := do
  if (← lacks W n self) = false then return !(← W.test c [← W.attr n self]) else return false
/-- Lib/optparse.py:688-713 -/
def checkCallback : O → M U O Unit := fun self => do
  if (← W.test "_ == _" [← W.attr "action" self, W.s "callback"]) = true then
    if (← W.test "callable(_)" [← W.attr "callback" self]) = false then badF W self "callback not callable: %r" (← W.attr "callback" self)
    else if (← notA W self "callback_args" "isinstance(_, tuple)") = true then badF W self "callback_args, if supplied, must be a tuple: not %r" (← W.attr "callback_args" self)
    else if (← notA W self "callback_kwargs" "isinstance(_, dict)") = true then badF W self "callback_kwargs, if supplied, must be a dict: not %r" (← W.attr "callback_kwargs" self)
  else if (← lacks W "callback" self) = false then badF W self "callback supplied (%r) for non-callback option" (← W.attr "callback" self)
  else if (← lacks W "callback_args" self) = false then bad_ W self (W.s "callback_args supplied for non-callback option")
  else if (← lacks W "callback_kwargs" self) = false then bad_ W self (W.s "callback_kwargs supplied for non-callback option")
/-- Lib/optparse.py:727-728 -/
def optStr : O → M U O O := fun self => do
  let a ← W.attr "_short_opts" self
  join W "/" (← W.call "_ + _" [a, ← W.attr "_long_opts" self])
/-- Lib/optparse.py:732-733 -/
def takesValue : O → M U O O := fun self => do return W.bool (!(← lacks W "type" self))
/-- Lib/optparse.py:735-739 -/
def getOptString : O → M U O O := fun self => do
  if (← W.truth (← W.attr "_long_opts" self)) = true then W.call "_[_]" [← W.attr "_long_opts" self, W.int 0] else W.call "_[_]" [← W.attr "_short_opts" self, W.int 0]
/-- Lib/optparse.py:744-749 -/
def checkValue : O × O × O → M U O O := fun (self, opt, v) => do
  let t ← W.attr "TYPE_CHECKER" self
  let c ← W.call "_.get(_)" [t, ← W.attr "type" self]
  if W.isNone c = true then return v else W.call "_(_, _, _)" [c, self, opt, v]
/-- Lib/optparse.py:751-756. None gives None, without a step. -/
def convertValue (n : Nat) : O × O × O → M U O O := fun (self, opt, v) => do
  if W.isNone v = true then return W.none
  else if (← W.test "_ == _" [← W.attr "nargs" self, W.int 1]) = true then W.call "_.check_value(_, _)" [self, opt, v]
  else
    let l ← over W n v [] fun r x => do return r ++ [← W.call "_.check_value(_, _)" [self, opt, x]]
    W.call "tuple(_)" [W.lst l]
/-- Lib/optparse.py:758-768 -/
def process : O × O × O × O × O → M U O O := fun (self, opt, v, values, parser) => do
  let v ← W.call "_.convert_value(_, _)" [self, opt, v]
  let a ← W.attr "action" self
  W.call "_.take_action(_, _, _, _, _, _)" [self, a, ← W.attr "dest" self, opt, v, values, parser]
/-- Lib/optparse.py:785-788 -/
def callBack (self opt v parser : O) : M U O Unit := do
  let a ← W.attr "callback_args" self
  let a ← if (← W.truth a) = true then pure a else pure (W.tup [])
  let k ← W.attr "callback_kwargs" self
  let k ← if (← W.truth k) = true then pure k else pure (W.clo "{}" [])
  do_ W "_(_, _, _, _, *_, **_)" [← W.attr "callback" self, self, opt, v, parser, a, k]
/-- Lib/optparse.py:770-798: the first of the ten names that is equal to `action`, and what it does; the arguments `opt` and `parser` go only to those that use them. -/
def takeAction : O × O × O × O × O × O × O → M U O O := fun (self, action, dest, opt, v, values, parser) => do
  let is (t : String) : M U O Bool := W.test "_ == _" [action, W.s t]
  let set (v : O) : M U O Unit := do_ W "setattr(_, _, _)" [values, dest, v]
  if (← is "store") = true then set v; return W.int 1
  else if (← is "store_const") = true then set (← W.attr "const" self); return W.int 1
  else if (← is "store_true") = true then set (W.bool true); return W.int 1
  else if (← is "store_false") = true then set (W.bool false); return W.int 1
  else if (← is "append") = true then do_ W "_.append(_)" [← W.call "_.ensure_value(_, _)" [values, dest, W.lst []], v]; return W.int 1
  else if (← is "append_const") = true then
    let l ← W.call "_.ensure_value(_, _)" [values, dest, W.lst []]
    do_ W "_.append(_)" [l, ← W.attr "const" self]; return W.int 1
  else if (← is "count") = true then set (← W.call "_ + _" [← W.call "_.ensure_value(_, _)" [values, dest, W.int 0], W.int 1]); return W.int 1
  else if (← is "callback") = true then callBack W self opt v parser; return W.int 1
  else if (← is "help") = true then do_ W "_.print_help()" [parser]; do_ W "_.exit()" [parser]; return W.int 1
  else if (← is "version") = true then do_ W "_.print_version()" [parser]; do_ W "_.exit()" [parser]; return W.int 1
  else raise (W.exc "ValueError" [← fmt W "unknown action %r" (← W.attr "action" self)])

/-- Lib/optparse.py:808-811 -/
def valuesInit (n : Nat) : O × Option O → M U O Unit := fun (self, d) => do
  let d := d.getD W.none
  if (← W.truth d) = true then over W n (← W.call "_.items()" [d]) () fun _ x => do
    let (a, v) ← W.pair x
    do_ W "setattr(_, _, _)" [self, a, v]
/-- Lib/optparse.py:813-814 -/
def valuesStr : O → M U O O := fun self => do W.call "str(_)" [← W.attr "__dict__" self]
/-- Lib/optparse.py:818-824 -/
def valuesEq : O × O → M U O O := fun (self, other) => do
  if (← W.test "isinstance(_, Values)" [other]) = true then
    let d ← W.attr "__dict__" self
    W.call "_ == _" [d, ← W.attr "__dict__" other]
  else if (← W.test "isinstance(_, dict)" [other]) = true then W.call "_ == _" [← W.attr "__dict__" self, other]
  else return W.glob "NotImplemented"
/-- Lib/optparse.py:826-837 -/
def updateCareful (n : Nat) : O × O → M U O Unit := fun (self, d) => do
  over W n (← W.call "dir(_)" [self]) () fun _ a => do
    if (← W.test "_ in _" [a, d]) = true then
      let v ← W.call "_[_]" [d, a]
      if W.isNone v = false then do_ W "setattr(_, _, _)" [self, a, v]
/-- Lib/optparse.py:839-845 -/
def updateLoose : O × O → M U O Unit := fun (self, d) => do do_ W "_.update(_)" [← W.attr "__dict__" self, d]
/-- Lib/optparse.py:847-853 -/
def update : O × O × O → M U O Unit := fun (self, d, mode) => do
  if (← W.test "_ == _" [mode, W.s "careful"]) = true then do_ W "_._update_careful(_)" [self, d]
  else if (← W.test "_ == _" [mode, W.s "loose"]) = true then do_ W "_._update_loose(_)" [self, d]
  else raise (W.exc "ValueError" [← fmt W "invalid update mode: %r" mode])
/-- Lib/optparse.py:855-858 -/
def readModule : O × O × Option O → M U O Unit := fun (self, m, mode) => do
  do_ W "__import__(_)" [m]
  let m ← W.call "sys.modules[_]" [m]
  do_ W "_._update(_, _)" [self, ← W.call "vars(_)" [m], mode.getD (W.s "careful")]
/-- Lib/optparse.py:860-863: the dict that the file is executed in is the one that is given on. The file is not closed here. -/
def readFile : O × O × Option O → M U O Unit := fun (self, f, mode) => do
  let d ← W.call "{}" []
  do_ W "exec(_, _)" [← W.call "_.read()" [← W.call "open(_)" [f]], d]
  do_ W "_._update(_, _)" [self, d, mode.getD (W.s "careful")]
/-- Lib/optparse.py:866: `not hasattr(self, attr) or getattr(self, attr) is None` -/
def unset (self a : O) : M U O Bool := do
  if (← W.test "hasattr(_, _)" [self, a]) = true then return W.isNone (← W.call "getattr(_, _)" [self, a]) else return true
/-- Lib/optparse.py:865-868 -/
def ensureValue : O × O × O → M U O O := fun (self, a, v) => do
  if (← unset W self a) = true then do_ W "setattr(_, _, _)" [self, a, v]
  W.call "getattr(_, _)" [self, a]
end
end PyLean.TextLibs.Op
