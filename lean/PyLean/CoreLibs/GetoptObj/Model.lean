import PyLean.CoreLibs.Cli.Getopt

/-!
Lib/getopt.py, CPython 3.15.2, in full: short and long options, optional arguments, abbreviations and `gnu_getopt`.

`shortHasArg`, `HasArg` and `beforeEq` are those of `Cli/Getopt.lean`, which has `getopt` without long options on strings; `Bridge` in `Law.lean` proves
that the two agree there. Items of `args` and of `longopts` are strings or any other objects `ω`, whose behaviour is `Behave`.

Scope limits: `shortopts` is a string, `args` a list or tuple, and no message catalogue is installed, so `gettext` returns its argument. An
object that is not a string has no side effects when it is looked at, and does not pass for an option.
-/

namespace PyLean.CoreLibs.GetoptObj

open PyLean PyLean.CoreLibs.Cli
open PyLean.CoreLibs.Cli.Getopt (HasArg shortHasArg beforeEq)

inductive Item (ω : Type) where
  | str (s : PStr)
  | obj (o : ω)
  deriving DecidableEq, Repr

/-- What an object that is not a string does where the module takes it for one: `none` if the test is false, or the exception. -/
structure Behave (ω : Type) where
  /-- `o.startswith(...)`. -/
  starts : ω → Option PyExc
  /-- `o == '--'`, `o[:2] == '--'` and `o[:1] == '-'`, one after the other. -/
  slices : ω → Option PyExc
  truth : ω → Except PyExc Bool

inductive Err where
  /-- `GetoptError(msg, opt)`. -/
  | getopt (msg opt : PStr)
  | py (e : PyExc)
  deriving DecidableEq, Repr

/-- An item of `opts`: `(name, value)`, or `(None, args)` of `gnu_getopt`. -/
inductive Got (ω : Type) where
  | opt (name : PStr) (value : Item ω)
  | args (l : List (Item ω))
  deriving DecidableEq, Repr

abbrev Res (ω : Type) := Except Err (List (Got ω) × List (Item ω))

def notRecognized (opt : PStr) : Err := .getopt (cs "option --" ++ opt ++ cs " not recognized") opt
def notRecognized1 (opt : Nat) : Err := .getopt (cs "option -" ++ [opt] ++ cs " not recognized") [opt]
def requires (opt : PStr) : Err := .getopt (cs "option --" ++ opt ++ cs " requires argument") opt
def requires1 (opt : Nat) : Err := .getopt (cs "option -" ++ [opt] ++ cs " requires argument") [opt]
def mustNot (opt : PStr) : Err := .getopt (cs "option --" ++ opt ++ cs " must not have an argument") opt
/-- `", ".join(l)`. -/
def joinComma : List PStr → PStr
  | [] => []
  | [a] => a
  | a :: l => a ++ cs ", " ++ joinComma l
def notUnique (opt : PStr) (l : List PStr) : Err :=
  .getopt (cs "option --" ++ opt ++ cs " not a unique prefix; possible options: " ++ joinComma l) opt

/-- `short_has_arg`, :220-228. -/
def shortHas (opt : Nat) (shortopts : PStr) : Except Err HasArg :=
  match shortHasArg opt shortopts with
  | some h => .ok h
  | none => .error (notRecognized1 opt)

section
variable {ω : Type} (B : Behave ω)

/-- `[o for o in longopts if o.startswith(opt)]`, :178. -/
def possible (opt : PStr) : List (Item ω) → Except Err (List PStr)
  | [] => .ok []
  | .str o :: l =>
    match possible opt l with
    | .error e => .error e
    | .ok r => .ok (if o.take opt.length = opt then o :: r else r)
  | .obj w :: l =>
    match B.starts w with
    | some e => .error (.py e)
    | none => possible opt l

def endsWith (s suffix : PStr) : Bool := s.drop (s.length - suffix.length) = suffix

/-- `long_has_args`, :177-202. -/
def longHas (opt : PStr) (longopts : List (Item ω)) : Except Err (HasArg × PStr) :=
  match possible B opt longopts with
  | .error e => .error e
  | .ok possibilities =>
    if possibilities = [] then .error (notRecognized opt)
    else if opt ∈ possibilities then .ok (.no, opt)
    else if opt ++ [61] ∈ possibilities then .ok (.yes, opt)
    else if opt ++ [61, 63] ∈ possibilities then .ok (.maybe, opt)
    else match possibilities with
      | [m] =>
        if endsWith m [61, 63] then .ok (.maybe, m.take (m.length - 2))
        else if endsWith m [61] then .ok (.yes, m.take (m.length - 1))
        else .ok (.no, m)
      | l => .error (notUnique opt l)

/-- The text after the first `=`. -/
def afterEq : PStr → Option PStr
  | [] => none
  | c :: l => if c = 61 then some l else afterEq l

/-- `opts.append(('--' + opt, optarg or ''))`, :171. -/
def append (opts : List (Got ω)) (opt : PStr) (optarg : Item ω) (args : List (Item ω)) : Res ω :=
  match optarg with
  | .str s => .ok (opts ++ [.opt (cs "--" ++ opt) (.str s)], args)
  | .obj w =>
    match B.truth w with
    | .error e => .error (.py e)
    | .ok b => .ok (opts ++ [.opt (cs "--" ++ opt) (if b then .obj w else .str [])], args)

/-- `do_longs`, :155-172. -/
def doLongs (opts : List (Got ω)) (text : PStr) (longopts args : List (Item ω)) : Res ω :=
  let optarg := afterEq text
  match longHas B (beforeEq text) longopts with
  | .error e => .error e
  | .ok (hasArg, opt) =>
    if hasArg ≠ .no then
      if optarg = none ∧ hasArg ≠ .maybe then
        match args with
        | [] => .error (requires opt)
        | a :: args => append B opts opt a args
      else append B opts opt (.str (optarg.getD [])) args
    else if optarg ≠ none then .error (mustNot opt)
    else append B opts opt (.str []) args

/-- `do_shorts`, :204-218. -/
def doShorts (shortopts : PStr) : List (Got ω) → PStr → List (Item ω) → Res ω
  | opts, [], args => .ok (opts, args)
  | opts, opt :: optstring, args =>
    match shortHas opt shortopts with
    | .error e => .error e
    | .ok .no => doShorts shortopts (opts ++ [.opt [45, opt] (.str [])]) optstring args
    | .ok h =>
      if optstring = [] ∧ h ≠ .maybe then
        match args with
        | [] => .error (requires1 opt)
        | a :: args => .ok (opts ++ [.opt [45, opt] a], args)
      else .ok (opts ++ [.opt [45, opt] (.str optstring)], args)

/-- `longopts` as given: a string, or an iterable, whose iteration may raise. -/
inductive Longs (ω : Type) where
  | one (s : PStr)
  | many (l : Except PyExc (List (Item ω)))

/-- :79-82 and :111-114. -/
def Longs.list : Longs ω → Except Err (List (Item ω))
  | .one s => .ok [.str s]
  | .many (.ok l) => .ok l
  | .many (.error e) => .error (.py e)

/-- The loop of `getopt`, :83-90. `fuel` bounds the passes; each takes an item. -/
def loop (shortopts : PStr) (longopts : List (Item ω)) : Nat → List (Got ω) → List (Item ω) → Res ω
  | 0, _, _ => .error (.py .modelFuel)
  | _ + 1, opts, [] => .ok (opts, [])
  | n + 1, opts, .obj w :: rest =>
    match B.starts w with
    | some e => .error (.py e)
    | none => .ok (opts, .obj w :: rest)
  | n + 1, opts, .str a :: rest =>
    if a.take 1 = [45] ∧ a ≠ [45] then
      if a = [45, 45] then .ok (opts, rest)
      else
        match (if a.take 2 = [45, 45] then doLongs B opts (a.drop 2) longopts rest else doShorts shortopts opts (a.drop 1) rest) with
        | .error e => .error e
        | .ok (opts, args) => loop shortopts longopts n opts args
    else .ok (opts, .str a :: rest)

/-- `getopt`, :49-92. -/
def getopt (args : List (Item ω)) (shortopts : PStr) (longopts : Longs ω) : Res ω :=
  match longopts.list with
  | .error e => .error e
  | .ok longopts => loop B shortopts longopts (args.length + 1) [] args

/-- `return_in_order`; `all_options_first`; neither. -/
inductive Mode where
  | order | first | mixed
  deriving DecidableEq

/-- :116-128; `posix` is the truth of `os.environ.get("POSIXLY_CORRECT")`. -/
def modeOf (posix : Bool) : PStr → PStr × Mode
  | 45 :: s => (s, .order)
  | 43 :: s => (s, .first)
  | s => (s, if posix then .first else .mixed)

/-- :136-138 and :141-143. -/
def flush (m : Mode) (opts : List (Got ω)) (prog : List (Item ω)) : List (Got ω) × List (Item ω) :=
  if m = .order ∧ prog ≠ [] then (opts ++ [.args prog], []) else (opts, prog)

/-- The loop of `gnu_getopt`, :130-153. -/
def gnuLoop (m : Mode) (shortopts : PStr) (longopts : List (Item ω)) : Nat → List (Got ω) → List (Item ω) → List (Item ω) → Res ω
  | 0, _, _, _ => .error (.py .modelFuel)
  | _ + 1, opts, prog, [] => .ok (opts, prog)
  | n + 1, opts, prog, .obj w :: rest =>
    match B.slices w with
    | some e => .error (.py e)
    | none =>
      if m = .first then .ok (opts, prog ++ .obj w :: rest)
      else gnuLoop m shortopts longopts n opts (prog ++ [.obj w]) rest
  | n + 1, opts, prog, .str a :: rest =>
    if a = [45, 45] then .ok (opts, prog ++ rest)
    else if a.take 2 = [45, 45] then
      match doLongs B (flush m opts prog).1 (a.drop 2) longopts rest with
      | .error e => .error e
      | .ok (opts', args) => gnuLoop m shortopts longopts n opts' (flush m opts prog).2 args
    else if a.take 1 = [45] ∧ a ≠ [45] then
      match doShorts shortopts (flush m opts prog).1 (a.drop 1) rest with
      | .error e => .error e
      | .ok (opts', args) => gnuLoop m shortopts longopts n opts' (flush m opts prog).2 args
    else if m = .first then .ok (opts, prog ++ .str a :: rest)
    else gnuLoop m shortopts longopts n opts (prog ++ [.str a]) rest

/-- `gnu_getopt`, :94-153. -/
def gnuGetopt (posix : Bool) (args : List (Item ω)) (shortopts : PStr) (longopts : Longs ω) : Res ω :=
  match longopts.list with
  | .error e => .error e
  | .ok longopts => gnuLoop B (modeOf posix shortopts).2 (modeOf posix shortopts).1 longopts (args.length + 1) [] [] args

end

end PyLean.CoreLibs.GetoptObj
