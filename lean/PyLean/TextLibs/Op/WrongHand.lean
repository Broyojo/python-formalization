import PyLean.TextLibs.Op.Tape
import PyLean.TextLibs.Op.ParserSpec

/-! Wrong functions that a reader could take for the right ones: none fulfils the statement of the function of Lib/optparse.py. -/

namespace PyLean.TextLibs.Op
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs raise)

/-- `_match_abbrev` that takes the first key that begins with the text, also where there are more -/
def matchFirst (W : World St V) (n : Nat) : V × V → M St V V := fun (t, m) => do
  if (← W.test "_ in _" [t, m]) = true then return t else
  let l ← over W n (← W.call "_.keys()" [m]) [] fun r w => do if (← asks W "_.startswith(_)" [w, t]) = true then return r ++ [w] else return r
  match l with
  | w :: _ => return w
  | [] => raise (W.exc "BadOptionError" [t])
theorem matchAbbrev_first : Refuted (matchAbbrev_only oW 9) (matchFirst oW 9) :=
  bad (matchAbbrev_only oW 9), (tx "--f", ob 0),
    { tape := [no, ok (ob 1), ok (ob 2), { stop := false, o := tx "--foo" }, ok (ob 3), yes, { stop := false, o := tx "--fob" }, ok (ob 3), yes, { stop := true }, ok (ob 5)] }
/-- `_match_abbrev` that does not ask first whether the text itself is a key, so that `--foo` is ambiguous next to `--foobar` -/
def matchNoExact (W : World St V) (n : Nat) : V × V → M St V V := fun a => matchAbbrev (skip "_ in _" W) n a
theorem matchAbbrev_noExact : Refuted (matchAbbrev_only oW 9) (matchNoExact oW 9) := bad (matchAbbrev_only oW 9), (tx "--foo", ob 0), { tape := [yes] }
/-- `_process_long_opt` that drops the value of `--flag=value` without a word -/
def longQuiet (W : World St V) : V × V × V → M St V Unit := fun (self, rargs, values) => do
  let arg ← W.call "_.pop(_)" [rargs, W.int 0]
  let (opt, _) ← W.pair (← W.call "_.split(_, _)" [arg, W.s "=", W.int 1])
  let opt ← W.call "_._match_long_opt(_)" [self, opt]
  let option ← W.call "_[_]" [← W.attr "_long_opt" self, opt]
  do_ W "_.process(_, _, _, _)" [option, opt, W.none, values, self]
theorem processLong_quiet : Refuted (processLong_only oW) (longQuiet oW) :=
  bad (processLong_only oW), (ob 0, ob 1, ob 2), { tape := [ok (tx "--flag=1"), yes, ok (tupV [tx "--flag", tx "1"]), ok none_, ok (tx "--flag"), ok (ob 3), ok (ob 4), ok (.at 1 [0])] }
/-- `check_values` that gives the arguments first, or only the values -/
theorem checkValues_turned : Refuted (checkValues_only oW) (fun (_, v, a) => return oW.tup [a, v]) := bad (checkValues_only oW), (ob 0, ob 1, ob 2), {}
theorem checkValues_values : Refuted (checkValues_only oW) (fun (_, v, _) => return v) := bad (checkValues_only oW), (ob 0, ob 1, ob 2), {}
/-- `get_option_group` that gives the parser itself for an option that is in no group -/
def groupOrSelf (W : World St V) : V × V → M St V V := fun (self, t) => do
  let o ← getOption W (self, t)
  if (← W.truth o) = true then W.attr "container" o else return W.none
theorem getGroup_orSelf : Refuted (getGroup_only oW) (groupOrSelf oW) := bad (getGroup_only oW), (ob 0, ob 1), { tape := [ok (ob 2), ok (ob 3), yes, yes, ok (ob 0)] }
end PyLean.TextLibs.Op
