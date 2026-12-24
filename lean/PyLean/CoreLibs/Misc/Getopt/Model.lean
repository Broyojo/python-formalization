import PyLean.Core

/-!
`Lib/getopt.py`, CPython 3.15.2: `GetoptError.__init__`, `getopt`, `gnu_getopt`, `do_longs`,
`long_has_args`, `do_shorts` and `short_has_arg`, mirrored line by line.

A `str` is its code points (`Str`), so lone surrogates (what `os.fsdecode` gives for undecodable
bytes in `sys.argv`) are in scope. `-` is 45, `:` 58, `=` 61, `?` 63 and `+` 43.

Scope: `args` is a list of `str` and `shortopts` a `str`. `longopts` is a `str` or any other object
(`LongArg`), which `list()` turns into its items, all `str`, and then returns or raises after any of
them: `iter()` (the `TypeError` of a non-iterable), `__next__`, `__len__` or `__length_hint__` can
raise, and so can the `__class__` that `isinstance` looks up first, before any item, with any
exception but `AttributeError` (which `isinstance` ignores, so `list()` runs).
`os.environ.get("POSIXLY_CORRECT")` is an input (`env`). `args` and `env` are their values when
`getopt` or `gnu_getopt` reads them, after `list(longopts)` has run (Lib/getopt.py:79-83, 111-130):
an iteration that runs code can change the caller's `args` list or `os.environ`, and the model
starts from what it left, with `args` still a list of `str`. `do_shorts` and `do_longs` called
directly take `opts` and `args` as two different lists, as `getopt` and `gnu_getopt` always pass
them (`args` is a new slice there): a call that passes one list as both is out of scope, since an
append to `opts` then also lands in `args` (with `xs = []`, `do_shorts(xs, 'ab', 'ab:', xs)`
appends `('-a', '')` to `xs` and then takes that tuple as `-b`'s argument).
`isinstance(longopts, str)` is true exactly for a `str`: an object whose `__class__` claims `str`
(Lib/getopt.py:79, 111) is out of scope. `gettext` returns its argument: there is no `messages` catalog for the locale, as on a
default install. Lib/getopt.py's globals (`GetoptError`, `_`, `os` and its functions), the builtins
it uses (`isinstance`, `str`, `list`, `len`, `range`, `ValueError`, `Exception`) and `os.environ`
itself are the ones a fresh import gives, also after `list(longopts)` has run: an iteration that
rebinds one or changes a class or function among them (as `getopt.GetoptError = KeyError` or a new
`GetoptError.__init__` does) is out of scope, one that changes what `os.environ` holds is not.
Subclasses of `str` and `list` that override methods are out of scope, and so are running out of
memory or recursion depth (`MemoryError`, `RecursionError`) and exceptions from signal handlers,
which any call can raise.

What the functions raise is an `Err`: a `GetoptError` (`GErr`: its `msg`, `opt` and `args`), or
another exception (`.py`, a `PyExc`: its class name and `str()`). Each `GetoptError` that
Lib/getopt.py raises is as `__init__` leaves it, and `GetoptError(msg[, opt])` called directly
takes a `str` `msg` and `opt` (docs: "The argument to the exception is a string"; `str()` of
`GetoptError(5)` raises `TypeError`). One that `isinstance` or `list(longopts)` raises
reaches the caller unchanged, with its `msg`, `opt` and `args` as they are then, whatever happened
to them since `__init__` (reassigned, deleted so that the class's `''` shows, or never set because
`__init__` never ran); it is in scope when its class is `GetoptError` itself (a subclass is out of
scope) and its `msg`, `opt` and every item of its `args` are `str`. Another exception is in scope
when its `str()` returns and holds no lone surrogate (a Lean `String` holds none). `str()` of a
`GetoptError` in scope is its `msg` (`GetoptError.__str__`, Lib/getopt.py:44-45).
-/

namespace PyLean.CoreLibs.Misc.Getopt

open PyLean

/-- A Python `str`: its code points. -/
abbrev Str := List Nat

def cps (s : String) : Str := s.toList.map Char.toNat

/-- What `short_has_arg` and `long_has_args` return: `False`, `True` or `'?'`. -/
inductive HasArg where
  | no
  | yes
  | opt
  deriving Repr, DecidableEq, Inhabited

/-- `if has_arg:`: `False` is false, `True` and `'?'` (a non-empty `str`) are true. -/
def HasArg.truth : HasArg → Bool
  | .no => false
  | _ => true

/-- `has_arg != '?'`. -/
def HasArg.neQ : HasArg → Bool
  | .opt => false
  | _ => true

/-- A `GetoptError`: `self.msg`, `self.opt` and `self.args`. -/
structure GErr where
  msg : Str
  opt : Str
  args : List Str
  deriving Repr, DecidableEq, Inhabited

/-- `GetoptError.__init__(self, msg, opt='')`, Lib/getopt.py:39-42: `self.msg = msg`,
`self.opt = opt`, then `Exception.__init__(self, msg, opt)` sets `args` to `(msg, opt)`. -/
def GErr.init (msg : Str) (opt : Str := []) : GErr :=
  { msg := msg, opt := opt, args := [msg, opt] }

/-- What a function raises. -/
inductive Err where
  | getopt (e : GErr)
  | py (e : PyExc)
  deriving Repr, DecidableEq, Inhabited

abbrev G (α : Type) := Except Err α

/-- `raise GetoptError(msg, opt)`. -/
def raiseG {α : Type} (msg opt : Str) : G α := .error (.getopt (GErr.init msg opt))

/-- An element of the options list: `(option, value)`, or `(None, prog_args)` from
`gnu_getopt` with a leading `'-'` (Lib/getopt.py:137, 142). -/
inductive Opt where
  | pair (name val : Str)
  | nonopts (args : List Str)
  deriving Repr, DecidableEq, Inhabited

/-- `longopts` as passed: a `str`, or another object, which `list()` turns into `items` and then
returns (`stop = none`) or raises `e` (`stop = some e`), any exception: a `GetoptError` keeps its
`msg`, `opt` and `args` (`.getopt`). A non-iterable raises `TypeError` before any item, and a
`__class__` that raises in `isinstance` raises its exception before any item, unless it is an
`AttributeError`, which `isinstance` ignores. -/
inductive LongArg where
  | str (s : Str)
  | iter (items : List Str) (stop : Option Err)
  deriving Repr, Inhabited

/-- `if isinstance(longopts, str): longopts = [longopts] else: longopts = list(longopts)`,
Lib/getopt.py:79-82 and 111-114. -/
def LongArg.toList : LongArg → G (List Str)
  | .str s => .ok [s]
  | .iter items none => .ok items
  | .iter _ (some e) => .error e

/-- `s.startswith(p, k)` for a non-empty `p`: false when `k > len(s)`. -/
def startsAt (s p : Str) (k : Nat) : Bool := p.isPrefixOf (s.drop k)

/-! Messages, `_(...) % ...` with `_` the identity. -/

/-- `'option -%s not recognized' % opt`, Lib/getopt.py:228. -/
def msgShortUnknown (opt : Str) : Str := cps "option -" ++ opt ++ cps " not recognized"
/-- `'option -%s requires argument' % opt`, Lib/getopt.py:211. -/
def msgShortReq (opt : Str) : Str := cps "option -" ++ opt ++ cps " requires argument"
/-- `'option --%s not recognized' % opt`, Lib/getopt.py:180. -/
def msgLongUnknown (opt : Str) : Str := cps "option --" ++ opt ++ cps " not recognized"
/-- `'option --%s requires argument' % opt`, Lib/getopt.py:167. -/
def msgLongReq (opt : Str) : Str := cps "option --" ++ opt ++ cps " requires argument"
/-- `'option --%s must not have an argument' % opt`, Lib/getopt.py:170. -/
def msgLongNoArg (opt : Str) : Str := cps "option --" ++ opt ++ cps " must not have an argument"
/-- `"option --%s not a unique prefix; possible options: %s" % (opt, ", ".join(possibilities))`,
Lib/getopt.py:190-194. -/
def msgNotUnique (opt : Str) (ps : List Str) : Str :=
  cps "option --" ++ opt ++ cps " not a unique prefix; possible options: " ++
    (ps.intersperse (cps ", ")).flatten

/-- The `for` loop of `short_has_arg`, Lib/getopt.py:221-227, at index `i` with `n` iterations
left; after the last one, the `raise` at :228. -/
def shortLoop (opt shortopts : Str) (i : Nat) : Nat → G HasArg
  | 0 => raiseG (msgShortUnknown opt) opt
  | n + 1 =>
    let c := shortopts.getD i 0
    -- `opt == shortopts[i] != ':'`
    if opt == [c] && c != 58 then
      if !startsAt shortopts [58] (i + 1) then .ok .no
      else if startsAt shortopts [58, 58] (i + 1) then .ok .opt
      else .ok .yes
    else shortLoop opt shortopts (i + 1) n

/-- `short_has_arg(opt, shortopts)`, Lib/getopt.py:220-228: `for i in range(len(shortopts))`. -/
def shortHasArg (opt shortopts : Str) : G HasArg :=
  shortLoop opt shortopts 0 shortopts.length

/-- `long_has_args(opt, longopts)`, Lib/getopt.py:177-202. -/
def longHasArgs (opt : Str) (longopts : List Str) : G (HasArg × Str) :=
  let possibilities := longopts.filter (fun o => opt.isPrefixOf o)
  if possibilities.isEmpty then raiseG (msgLongUnknown opt) opt
  else if possibilities.contains opt then .ok (.no, opt)
  else if possibilities.contains (opt ++ [61]) then .ok (.yes, opt)
  else if possibilities.contains (opt ++ [61, 63]) then .ok (.opt, opt)
  else if possibilities.length > 1 then raiseG (msgNotUnique opt possibilities) opt
  else
    -- `assert len(possibilities) == 1`; `unique_match = possibilities[0]`
    match possibilities with
    | [uniqueMatch] =>
      if [61, 63].isSuffixOf uniqueMatch then .ok (.opt, uniqueMatch.dropLast.dropLast)
      else
        let hasArg := [61].isSuffixOf uniqueMatch
        let uniqueMatch := if hasArg then uniqueMatch.dropLast else uniqueMatch
        .ok (if hasArg then .yes else .no, uniqueMatch)
    | _ => .error (.py (.assertionError ""))

/-- `optarg or ''` for `optarg` `None` or a `str`. -/
def orEmpty : Option Str → Str
  | none => []
  | some [] => []
  | some s => s

/-- `do_longs(opts, opt, longopts, args)`, Lib/getopt.py:155-172. `opts` is the list's contents;
it is appended to only on success. -/
def doLongs (opts : List Opt) (opt : Str) (longopts : List Str) (args : List Str) :
    G (List Opt × List Str) := do
  -- `i = opt.index('=')`, `ValueError` → `optarg = None`
  let (opt, optarg) : Str × Option Str :=
    match opt.idxOf? 61 with
    | none => (opt, none)
    | some i => (opt.take i, some (opt.drop (i + 1)))
  let (hasArg, opt) ← longHasArgs opt longopts
  let (optarg, args) ← (if hasArg.truth then
      if optarg.isNone && hasArg.neQ then
        match args with
        | [] => raiseG (msgLongReq opt) opt
        | a :: rest => pure (some a, rest)
      else pure (optarg, args)
    else if optarg.isSome then raiseG (msgLongNoArg opt) opt
    else pure (optarg, args) : G (Option Str × List Str))
  pure (opts ++ [.pair ([45, 45] ++ opt) (orEmpty optarg)], args)

/-- `do_shorts(opts, optstring, shortopts, args)`, Lib/getopt.py:204-218. It appends to `opts`
in place, so the list's contents are returned with the outcome, also when it raises. When an
option takes its argument (:213-214), `optstring` becomes `''` and the `while` ends there. -/
def doShorts (opts : List Opt) : Str → Str → List Str → List Opt × G (List Str)
  | [], _, args => (opts, .ok args)
  | c :: optstring, shortopts, args =>
    match shortHasArg [c] shortopts with
    | .error e => (opts, .error e)
    | .ok hasArg =>
      if hasArg.truth then
        if optstring == [] && hasArg.neQ then
          match args with
          | [] => (opts, raiseG (msgShortReq [c]) [c])
          | a :: rest => (opts ++ [.pair [45, c] a], .ok rest)
        else (opts ++ [.pair [45, c] optstring], .ok args)
      else doShorts (opts ++ [.pair [45, c] []]) optstring shortopts args

/-- The `while` loop of `getopt`, Lib/getopt.py:83-90, with fuel. `same` is whether `args` is
still the caller's list object (no iteration has rebound it). -/
def getoptLoop (shortopts : Str) (longopts : List Str) :
    Nat → List Opt → List Str → Bool → G (List Opt × List Str × Bool)
  | 0, _, _, _ => .error (.py .modelFuel)
  | fuel + 1, opts, args, same =>
    match args with
    | [] => .ok (opts, args, same)
    | a :: rest =>
      if [45].isPrefixOf a && a != [45] then
        if a == [45, 45] then .ok (opts, rest, false)
        else if [45, 45].isPrefixOf a then do
          let (opts, args) ← doLongs opts (a.drop 2) longopts rest
          getoptLoop shortopts longopts fuel opts args false
        else do
          let (opts, r) := doShorts opts (a.drop 1) shortopts rest
          let args ← r
          getoptLoop shortopts longopts fuel opts args false
      else .ok (opts, args, same)

/-- `getopt(args, shortopts, longopts=[])`, Lib/getopt.py:49-92: the options, the remaining
arguments, and whether that list is `args` itself. -/
def getopt (args : List Str) (shortopts : Str) (longopts : LongArg := .iter [] none) :
    G (List Opt × List Str × Bool) := do
  let longopts ← longopts.toList
  getoptLoop shortopts longopts (args.length + 1) [] args true

/-- The `while` loop of `gnu_getopt`, Lib/getopt.py:130-151, with fuel. -/
def gnuLoop (shortopts : Str) (longopts : List Str) (allOptionsFirst returnInOrder : Bool) :
    Nat → List Opt → List Str → List Str → G (List Opt × List Str)
  | 0, _, _, _ => .error (.py .modelFuel)
  | fuel + 1, opts, progArgs, args =>
    match args with
    | [] => .ok (opts, progArgs)
    | a :: rest =>
      if a == [45, 45] then .ok (opts, progArgs ++ rest)
      else if a.take 2 == [45, 45] then do
        let (opts, progArgs) :=
          if returnInOrder && !progArgs.isEmpty then (opts ++ [.nonopts progArgs], [])
          else (opts, progArgs)
        let (opts, args) ← doLongs opts (a.drop 2) longopts rest
        gnuLoop shortopts longopts allOptionsFirst returnInOrder fuel opts progArgs args
      else if a.take 1 == [45] && a != [45] then do
        let (opts, progArgs) :=
          if returnInOrder && !progArgs.isEmpty then (opts ++ [.nonopts progArgs], [])
          else (opts, progArgs)
        let (opts, r) := doShorts opts (a.drop 1) shortopts rest
        let args ← r
        gnuLoop shortopts longopts allOptionsFirst returnInOrder fuel opts progArgs args
      else if allOptionsFirst then .ok (opts, progArgs ++ args)
      else gnuLoop shortopts longopts allOptionsFirst returnInOrder fuel opts (progArgs ++ [a]) rest

/-- Truth of `os.environ.get("POSIXLY_CORRECT")`: set and non-empty. -/
def envTruth : Option Str → Bool
  | some (_ :: _) => true
  | _ => false

/-- `gnu_getopt(args, shortopts, longopts=[])`, Lib/getopt.py:94-153. `env` is
`os.environ.get("POSIXLY_CORRECT")`, read only when `shortopts` starts with neither `-` nor `+`. -/
def gnuGetopt (args : List Str) (shortopts : Str) (longopts : LongArg := .iter [] none)
    (env : Option Str := none) : G (List Opt × List Str) := do
  let longopts ← longopts.toList
  let (shortopts, allOptionsFirst, returnInOrder) :=
    if [45].isPrefixOf shortopts then (shortopts.drop 1, false, true)
    else if [43].isPrefixOf shortopts then (shortopts.drop 1, true, false)
    else if envTruth env then (shortopts, true, false)
    else (shortopts, false, false)
  gnuLoop shortopts longopts allOptionsFirst returnInOrder (args.length + 1) [] [] args

end PyLean.CoreLibs.Misc.Getopt
