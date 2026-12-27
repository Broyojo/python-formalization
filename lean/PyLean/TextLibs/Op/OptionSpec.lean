import PyLean.TextLibs.Op.Option

/-! What `Option` and `Values` of Lib/optparse.py:547-868 do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Op

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX Tries cs tries_congr)

section
variable {U O : Type} (W : World U O)

/-- The two lists of strings are new and empty; then `_check_opt_strings` gets all strings, `_set_opt_strings` what that gives and `_set_attrs` the dict of the keyword arguments; then each of CHECK_METHODS is called with the option. -/
def OptInitIs (n : Nat) (a : O × List O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, opts, attrs) := a
  after l := W.call "[]" []; then! W.setattr "_short_opts" self l; after l := W.call "[]" []; then! W.setattr "_long_opts" self l;
  after l := W.call "_._check_opt_strings(_)" [self, W.tup opts]; then! W.call "_._set_opt_strings(_)" [self, l]; then! W.call "_._set_attrs(_)" [self, attrs];
  after c := W.attr "CHECK_METHODS" self; Over W h n c () (fun _ c s k => then! W.call "_(_)" [c, self]; gives ()) s k
theorem optInit_only (n : Nat) : Only (fun a s R => OptInitIs W n a s (Ret R) (Err R)) (optInit W n) := by same_op OptInitIs optInit []
/-- The list of the strings that are true, in their order; TypeError if there is none. `self` is not looked at. -/
def CheckOptStringsIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Over W h n a.2 [] (fun r x s k => after b := W.truth x; if b = true then gives (r ++ [x]) else gives r) s fun (r : List O) s =>
  if r.isEmpty = true then raises "TypeError" (cs "at least one option string must be supplied") else gives (W.lst r)
theorem checkOptStrings_only (n : Nat) : Only (fun a s R => CheckOptStringsIs W n a s (Ret R) (Err R)) (checkOptStrings W n) := by same_op CheckOptStringsIs checkOptStrings []
/-- What happens with one string. Less than 2 characters: OptionError. Exactly 2, with `-` first and another second: it goes to `_short_opts`, else OptionError. More, with `--` first and no `-` third: to `_long_opts`, else OptionError. The
length is asked for a second time if the first is not less than 2. The error has the option, whose strings so far are those before this one. -/
def SetOptStringIs (h : O → U → Prop) (self x : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let put (l t : String) (b : Bool) (s : U) : Prop := if b = false then BadOpt W h self t x s else after l := W.attr l self; then! W.call "_.append(_)" [l, x]; gives ()
  let short := put "_short_opts" "invalid short option string %r: must be of the form -x, (x any non-dash char)"
  let long := put "_long_opts" "invalid long option string %r: must start with --, followed by non-dash"
  after l := W.num "len(_)" [x]; if l < 2 then BadOpt W h self "invalid option string %r: must be at least two characters long" x s else
  after l := W.num "len(_)" [x];
  if l = 2 then
    after c := W.call "_[_]" [x, W.int 0]; after b := W.test "_ == _" [c, W.s "-"]; if b = true then after c := W.call "_[_]" [x, W.int 1]; Go h (W.test "_ != _" [c, W.s "-"]) s short else short false s
  else
    after c := W.call "_[_:_]" [x, W.int 0, W.int 2]; after b := W.test "_ == _" [c, W.s "--"]; if b = true then after c := W.call "_[_]" [x, W.int 2]; Go h (W.test "_ != _" [c, W.s "-"]) s long else long false s
def SetOptStringsIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Over W h n a.2 () (fun _ x s k => SetOptStringIs W h a.1 x s k) s k
theorem setOptStrings_only (n : Nat) : Only (fun a s R => SetOptStringsIs W n a s (Ret R) (Err R)) (setOptStrings W n) := by same_op SetOptStringsIs setOptStrings [setOptString, SetOptStringIs, shortOk, longOk, badF, bad_]
/-- One name of ATTRS: a value in the dict becomes the attribute and leaves the dict; without one the attribute is NO_DEFAULT for `default` and None for the others. -/
def SetAttrIs (h : O → U → Prop) (self attrs x : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after b := W.test "_ in _" [x, attrs];
  if b = true then after v := W.call "_[_]" [attrs, x]; then! W.call "setattr(_, _, _)" [self, x, v]; then! W.call "del _[_]" [attrs, x]; gives ()
  else after b := W.test "_ == _" [x, W.s "default"]; if b = true then (then! W.call "setattr(_, _, _)" [self, x, W.glob "NO_DEFAULT"]; gives ()) else then! W.call "setattr(_, _, _)" [self, x, W.none]; gives ()
/-- All names of ATTRS in their order; if the dict is still true, OptionError with the sorted names that are left. -/
def SetAttrsIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, attrs) := a
  after l := W.attr "ATTRS" self; Over W h n l () (fun _ x s k => SetAttrIs W h self attrs x s k) s fun _ s =>
  after b := W.truth attrs; if b = true then after l := W.call "_.keys()" [attrs]; after l := W.call "sorted(_)" [l]; after t := join W ", " l; BadOpt W h self "invalid keyword arguments: %s" t s else gives ()
theorem setAttrs_only (n : Nat) : Only (fun a s R => SetAttrsIs W n a s (Ret R) (Err R)) (setAttrs W n) := by same_op SetAttrsIs setAttrs [setAttr, SetAttrIs, badF, bad_]
/-- No action is `store`; one that is not in ACTIONS is an OptionError. -/
def CheckActionIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after x := W.attr "action" a; if W.isNone x = true then Go h (W.setattr "action" a (W.s "store")) s k else
  after x := W.attr "action" a; after l := W.attr "ACTIONS" a; after b := W.test "_ in _" [x, l]; if b = false then after x := W.attr "action" a; BadOpt W h a "invalid action: %r" x s else gives ()
theorem checkAction_only : Only (fun a s R => CheckActionIs W a s (Ret R) (Err R)) (checkAction W) := by same_op CheckActionIs checkAction [lacks, badF, bad_]
/-- No type: for an action that always has one, `choice` if there are choices, else `string`; no type stays None for the others. A type that is given: a class becomes its name, then `str` becomes `string`; then it has to be one of TYPES, and
then the action one of TYPED_ACTIONS, or OptionError. -/
def CheckTypeIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let known (s : U) : Prop := after t := W.attr "type" a; after l := W.attr "TYPES" a; after b := W.test "_ in _" [t, l]; if b = false then after t := W.attr "type" a; BadOpt W h a "invalid option type: %r" t s else
    after x := W.attr "action" a; after l := W.attr "TYPED_ACTIONS" a; after b := W.test "_ in _" [x, l]; if b = false then after x := W.attr "action" a; BadOpt W h a "must not supply a type for action %r" x s else gives ()
  let text (s : U) : Prop := after t := W.attr "type" a; after b := W.test "_ == _" [t, W.s "str"]; if b = true then (then! W.setattr "type" a (W.s "string"); known s) else known s
  after t := W.attr "type" a;
  if W.isNone t = true then
    after x := W.attr "action" a; after l := W.attr "ALWAYS_TYPED_ACTIONS" a; after b := W.test "_ in _" [x, l];
    if b = true then after c := W.attr "choices" a; Go h (W.setattr "type" a (W.s (if W.isNone c = false then "choice" else "string"))) s k else gives ()
  else after t := W.attr "type" a; after b := W.test "isinstance(_, type)" [t]; if b = true then (after t := W.attr "type" a; after t := W.attr "__name__" t; then! W.setattr "type" a t; text s) else text s
theorem checkType_only : Only (fun a s R => CheckTypeIs W a s (Ret R) (Err R)) (checkType W) := by same_op CheckTypeIs checkType [checkGivenType, lacks, badF, bad_]; steps
/-- The type `choice` needs choices, a tuple or a list; every other type must have none. The name of the wrong type is what stands between the first two quotes of its text. -/
def CheckChoiceAttrIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.attr "type" a; after b := W.test "_ == _" [t, W.s "choice"]; after c := W.attr "choices" a;
  if b = true then
    if W.isNone c = true then RaiseIt W h "OptionError" (W.s "must supply a list of choices for type 'choice'") a s else
    after c := W.attr "choices" a; after b := W.test "isinstance(_, (tuple, list))" [c];
    if b = false then
      after c := W.attr "choices" a; after t := W.call "type(_)" [c]; after t := W.call "str(_)" [t]; after t := W.call "_.split(_)" [t, W.s "'"]; after t := W.call "_[_]" [t, W.int 1];
      BadOpt W h a "choices must be a list of strings ('%s' supplied)" t s
    else gives ()
  else if W.isNone c = false then after t := W.attr "type" a; BadOpt W h a "must not supply choices for type %r" t s else gives ()
theorem checkChoiceAttr_only : Only (fun a s R => CheckChoiceAttrIs W a s (Ret R) (Err R)) (checkChoiceAttr W) := by same_op CheckChoiceAttrIs checkChoiceAttr [lacks, badF, bad_]; steps
/-- An option without `dest` that stores a value, or has a type, gets one: the first long string without `--` and with `_` for each `-`, or if there is none the second character of the first short string. -/
def CheckDestIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let rest (t : Bool) (s : U) : Prop :=
    after d := W.attr "dest" a; if W.isNone d = true then
      if t = true then
        after l := W.attr "_long_opts" a; after b := W.truth l;
        if b = true then
          after l := W.attr "_long_opts" a; after x := W.call "_[_]" [l, W.int 0]; after x := W.call "_[_:]" [x, W.int 2]; after x := W.call "_.replace(_, _)" [x, W.s "-", W.s "_"]; Go h (W.setattr "dest" a x) s k
        else after l := W.attr "_short_opts" a; after x := W.call "_[_]" [l, W.int 0]; after x := W.call "_[_]" [x, W.int 1]; Go h (W.setattr "dest" a x) s k
      else gives ()
    else gives ()
  after x := W.attr "action" a; after l := W.attr "STORE_ACTIONS" a; after b := W.test "_ in _" [x, l]; if b = true then rest true s else after t := W.attr "type" a; rest (!W.isNone t) s
theorem checkDest_only : Only (fun a s R => CheckDestIs W a s (Ret R) (Err R)) (checkDest W) := by same_op CheckDestIs checkDest [lacks, wantsDest]
/-- `const` only for the actions of CONST_ACTIONS; an action of these without `const` is no error. -/
def CheckConstIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after x := W.attr "action" a; after l := W.attr "CONST_ACTIONS" a; after b := W.test "_ in _" [x, l]; if b = true then gives () else
  after c := W.attr "const" a; if W.isNone c = true then gives () else after x := W.attr "action" a; BadOpt W h a "'const' must not be supplied for action %r" x s
theorem checkConst_only : Only (fun a s R => CheckConstIs W a s (Ret R) (Err R)) (checkConst W) := by
  same_op CheckConstIs checkConst [lacks, badF, bad_]; iterate 3 nx
  rename_i b _; cases b
  · simp only [ite_true, Bool.false_eq_true, ite_false]; nx; rename_i c _; cases W.isNone c <;> simp only [ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false]
  · simp only [ite_true, Bool.true_eq_false, ite_false]
/-- For the actions of TYPED_ACTIONS no `nargs` is 1, and any other value stays, checked by nobody; for the rest `nargs` is an OptionError. -/
def CheckNargsIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after x := W.attr "action" a; after l := W.attr "TYPED_ACTIONS" a; after b := W.test "_ in _" [x, l]; after c := W.attr "nargs" a;
  if b = true then if W.isNone c = true then Go h (W.setattr "nargs" a (W.int 1)) s k else gives ()
  else if W.isNone c = false then after x := W.attr "action" a; BadOpt W h a "'nargs' must not be supplied for action %r" x s else gives ()
theorem checkNargs_only : Only (fun a s R => CheckNargsIs W a s (Ret R) (Err R)) (checkNargs W) := by same_op CheckNargsIs checkNargs [lacks, badF, bad_]; steps
/-- For `callback`: the callback has to be callable, the arguments a tuple or None, the keywords a dict or None, asked in this order; for another action each of the three has to be None, in this order. The first that is wrong is the
OptionError. -/
def CheckCallbackIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let wrong (n t : String) (s : U) : Prop := after c := W.attr n a; BadOpt W h a t c s
  let kwargs (s : U) : Prop := after c := W.attr "callback_kwargs" a; if W.isNone c = false then
      after c := W.attr "callback_kwargs" a; after b := W.test "isinstance(_, dict)" [c]; if (!b) = true then wrong "callback_kwargs" "callback_kwargs, if supplied, must be a dict: not %r" s else gives ()
    else gives ()
  after x := W.attr "action" a; after b := W.test "_ == _" [x, W.s "callback"];
  if b = true then
    after c := W.attr "callback" a; after b := W.test "callable(_)" [c]; if b = false then wrong "callback" "callback not callable: %r" s else
    after c := W.attr "callback_args" a; if W.isNone c = false then
      after c := W.attr "callback_args" a; after b := W.test "isinstance(_, tuple)" [c]; if (!b) = true then wrong "callback_args" "callback_args, if supplied, must be a tuple: not %r" s else kwargs s
    else kwargs s
  else
    after c := W.attr "callback" a; if W.isNone c = false then wrong "callback" "callback supplied (%r) for non-callback option" s else
    after c := W.attr "callback_args" a; if W.isNone c = false then RaiseIt W h "OptionError" (W.s "callback_args supplied for non-callback option") a s else
    after c := W.attr "callback_kwargs" a; if W.isNone c = false then RaiseIt W h "OptionError" (W.s "callback_kwargs supplied for non-callback option") a s else gives ()
theorem checkCallback_only : Only (fun a s R => CheckCallbackIs W a s (Ret R) (Err R)) (checkCallback W) := by same_op CheckCallbackIs checkCallback [lacks, notA, badF, bad_]
/-- The short strings and then the long ones, joined by `/` -/
def OptStrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after x := W.attr "_short_opts" a; after y := W.attr "_long_opts" a; after l := W.call "_ + _" [x, y]; Go h (join W "/" l) s k
theorem optStr_only : Only (fun a s R => OptStrIs W a s (Ret R) (Err R)) (optStr W) := by same_op OptStrIs optStr []
/-- True if and only if the type is not None -/
def TakesValueIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after t := W.attr "type" a; gives (W.bool (!W.isNone t))
theorem takesValue_only : Only (fun a s R => TakesValueIs W a s (Ret R) (Err R)) (takesValue W) := by same_op TakesValueIs takesValue [lacks]
/-- The first long string, or the first short one if there is no long one -/
def GetOptStringIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.attr "_long_opts" a; after b := W.truth l; after l := W.attr (if b = true then "_long_opts" else "_short_opts") a; Go h (W.call "_[_]" [l, W.int 0]) s k
theorem getOptString_only : Only (fun a s R => GetOptStringIs W a s (Ret R) (Err R)) (getOptString W) := by same_op GetOptStringIs getOptString []; steps
/-- What the checker of the type gives for the option, the string and the value; the value itself for a type without a checker -/
def CheckValueIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after m := W.attr "TYPE_CHECKER" a.1; after t := W.attr "type" a.1; after c := W.call "_.get(_)" [m, t]; if W.isNone c = true then gives a.2.2 else Go h (W.call "_(_, _, _)" [c, a.1, a.2.1, a.2.2]) s k
theorem checkValue_only : Only (fun a s R => CheckValueIs W a s (Ret R) (Err R)) (checkValue W) := by same_op CheckValueIs checkValue []
/-- None for None. With `nargs == 1` what `check_value` gives for the value, else the tuple of what it gives for each item, in their order; the first exception ends it. -/
def ConvertValueIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, opt, v) := a
  if W.isNone v = true then gives W.none else
  after m := W.attr "nargs" self; after b := W.test "_ == _" [m, W.int 1]; if b = true then Go h (W.call "_.check_value(_, _)" [self, opt, v]) s k else
  Over W h n v [] (fun r x s k => after x := W.call "_.check_value(_, _)" [self, opt, x]; gives (r ++ [x])) s fun l s => Go h (W.call "tuple(_)" [W.lst l]) s k
theorem convertValue_only (n : Nat) : Only (fun a s R => ConvertValueIs W n a s (Ret R) (Err R)) (convertValue W n) := by same_op ConvertValueIs convertValue []
/-- First the value is converted; then `take_action` gets the action, the destination, the string, the converted value, the values and the parser. -/
def ProcessIs (a : O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, opt, v, values, parser) := a
  after v := W.call "_.convert_value(_, _)" [self, opt, v]; after x := W.attr "action" self; after d := W.attr "dest" self; Go h (W.call "_.take_action(_, _, _, _, _, _)" [self, x, d, opt, v, values, parser]) s k
theorem process_only : Only (fun a s R => ProcessIs W a s (Ret R) (Err R)) (process W) := by same_op ProcessIs process []
/-- The callback gets the option, the string, the value and the parser, then the arguments and keywords of the option; those that are false are `()` and `{}`. -/
def CallBackIs (h : O → U → Prop) (self opt v parser : O) (s : U) (k : U → Prop) : Prop :=
  let last (x y : O) (s : U) : Prop := after c := W.attr "callback" self; Do W h "_(_, _, _, _, *_, **_)" [c, self, opt, v, parser, x, y] s k
  let kws (x : O) (s : U) : Prop := after y := W.attr "callback_kwargs" self; after b := W.truth y; if b = true then last x y s else last x (W.clo "{}" []) s
  after x := W.attr "callback_args" self; after b := W.truth x; if b = true then kws x s else kws (W.tup []) s
/-- The names are compared with `action` in this order, and the first that is equal decides; then the result is 1. `append` and `append_const` add to the list that `ensure_value` gives for a new empty one, `count` sets one more than what it
gives for 0. `help` and `version` print and then call `exit`. No name: ValueError with `self.action`, which is not the argument. -/
def TakeActionIs (a : O × O × O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, action, dest, opt, v, values, parser) := a
  let one (s : U) : Prop := gives (W.int 1)
  let set (v : O) (s : U) : Prop := Do W h "setattr(_, _, _)" [values, dest, v] s one
  let is (t : String) (yes no : U → Prop) (s : U) : Prop := after b := W.test "_ == _" [action, W.s t]; if b = true then yes s else no s
  let ensure (d : O) (s : U) (k : O → U → Prop) : Prop := Go h (W.call "_.ensure_value(_, _)" [values, dest, d]) s k
  is "store" (set v) (
  is "store_const" (fun s => after c := W.attr "const" self; set c s) (
  is "store_true" (set (W.bool true)) (
  is "store_false" (set (W.bool false)) (
  is "append" (fun s => ensure (W.lst []) s fun l s => Do W h "_.append(_)" [l, v] s one) (
  is "append_const" (fun s => ensure (W.lst []) s fun l s => after c := W.attr "const" self; Do W h "_.append(_)" [l, c] s one) (
  is "count" (fun s => ensure (W.int 0) s fun x s => after x := W.call "_ + _" [x, W.int 1]; set x s) (
  is "callback" (fun s => CallBackIs W h self opt v parser s one) (
  is "help" (fun s => then! W.call "_.print_help()" [parser]; Do W h "_.exit()" [parser] s one) (
  is "version" (fun s => then! W.call "_.print_version()" [parser]; Do W h "_.exit()" [parser] s one) (
  fun s => after x := W.attr "action" self; RaiseF W h "ValueError" "unknown action %r" x s)))))))))) s
theorem takeAction_only : Only (fun a s R => TakeActionIs W a s (Ret R) (Err R)) (takeAction W) := by same_op TakeActionIs takeAction [callBack, CallBackIs]

/-- Each pair of the defaults becomes an attribute; false defaults, also none, give no attribute. -/
def ValuesInitIs (n : Nat) (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.truth (a.2.getD W.none); if b = true then
    after l := W.call "_.items()" [a.2.getD W.none]; Over W h n l () (fun _ x s k => after x := W.pair x; then! W.call "setattr(_, _, _)" [a.1, x.1, x.2]; gives ()) s k
  else gives ()
theorem valuesInit_only (n : Nat) : Only (fun a s R => ValuesInitIs W n a s (Ret R) (Err R)) (valuesInit W n) := by same_op ValuesInitIs valuesInit []
/-- The text of the dict of the object -/
def ValuesStrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after d := W.attr "__dict__" a; Go h (W.call "str(_)" [d]) s k
theorem valuesStr_only : Only (fun a s R => ValuesStrIs W a s (Ret R) (Err R)) (valuesStr W) := by same_op ValuesStrIs valuesStr []
/-- What `==` gives for the two dicts, or for the dict of this object and a dict; NotImplemented for anything else -/
def ValuesEqIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "isinstance(_, Values)" [a.2]; if b = true then after d := W.attr "__dict__" a.1; after e := W.attr "__dict__" a.2; Go h (W.call "_ == _" [d, e]) s k else
  after b := W.test "isinstance(_, dict)" [a.2]; if b = true then after d := W.attr "__dict__" a.1; Go h (W.call "_ == _" [d, a.2]) s k else gives (W.glob "NotImplemented")
theorem valuesEq_only : Only (fun a s R => ValuesEqIs W a s (Ret R) (Err R)) (valuesEq W) := by same_op ValuesEqIs valuesEq []
/-- For each name of `dir(self)` that is in the dict with a value that is not None the attribute is set; the other names of the dict are passed over. -/
def UpdateCarefulIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "dir(_)" [a.1]; Over W h n l () (fun _ x s k => after b := W.test "_ in _" [x, a.2]; if b = true then after v := W.call "_[_]" [a.2, x];
    if W.isNone v = false then (then! W.call "setattr(_, _, _)" [a.1, x, v]; gives ()) else gives () else gives ()) s k
theorem updateCareful_only (n : Nat) : Only (fun a s R => UpdateCarefulIs W n a s (Ret R) (Err R)) (updateCareful W n) := by same_op UpdateCarefulIs updateCareful []
/-- The dict of the object is updated with all of the dict. -/
def UpdateLooseIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after d := W.attr "__dict__" a.1; then! W.call "_.update(_)" [d, a.2]; gives ()
theorem updateLoose_only : Only (fun a s R => UpdateLooseIs W a s (Ret R) (Err R)) (updateLoose W) := by same_op UpdateLooseIs updateLoose []
/-- `_update_careful` for `careful`, `_update_loose` for `loose`, ValueError with the repr of the mode for any other -/
def UpdateIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "_ == _" [a.2.2, W.s "careful"]; if b = true then (then! W.call "_._update_careful(_)" [a.1, a.2.1]; gives ()) else
  after b := W.test "_ == _" [a.2.2, W.s "loose"]; if b = true then (then! W.call "_._update_loose(_)" [a.1, a.2.1]; gives ()) else RaiseF W h "ValueError" "invalid update mode: %r" a.2.2 s
theorem update_only : Only (fun a s R => UpdateIs W a s (Ret R) (Err R)) (update W) := by same_op UpdateIs update []
/-- The module is imported and then looked up in `sys.modules`; `_update` gets its variables and the mode, `careful` if none is given. -/
def ReadModuleIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "__import__(_)" [a.2.1]; after m := W.call "sys.modules[_]" [a.2.1]; after v := W.call "vars(_)" [m]; then! W.call "_._update(_, _)" [a.1, v, a.2.2.getD (W.s "careful")]; gives ()
theorem readModule_only : Only (fun a s R => ReadModuleIs W a s (Ret R) (Err R)) (readModule W) := by same_op ReadModuleIs readModule []
/-- The text of the file is executed in a new dict, and `_update` gets this dict and the mode, `careful` if none is given. -/
def ReadFileIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after d := W.call "{}" []; after f := W.call "open(_)" [a.2.1]; after t := W.call "_.read()" [f]; then! W.call "exec(_, _)" [t, d]; then! W.call "_._update(_, _)" [a.1, d, a.2.2.getD (W.s "careful")]; gives ()
theorem readFile_only : Only (fun a s R => ReadFileIs W a s (Ret R) (Err R)) (readFile W) := by same_op ReadFileIs readFile []
/-- An attribute that is not there, or is None, is set to the value; the result is the attribute as it is then. -/
def EnsureValueIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let get (s : U) : Prop := Go h (W.call "getattr(_, _)" [a.1, a.2.1]) s k
  let put (s : U) : Prop := then! W.call "setattr(_, _, _)" [a.1, a.2.1, a.2.2]; get s
  after b := W.test "hasattr(_, _)" [a.1, a.2.1]; if b = true then after v := W.call "getattr(_, _)" [a.1, a.2.1]; if W.isNone v = true then put s else get s else put s
theorem ensureValue_only : Only (fun a s R => EnsureValueIs W a s (Ret R) (Err R)) (ensureValue W) := by same_op EnsureValueIs ensureValue [unset]
end
end PyLean.TextLibs.Op
