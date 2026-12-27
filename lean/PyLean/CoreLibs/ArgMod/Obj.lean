import PyLean.CoreLibs.Cli.Steps

/-!
Lib/argparse.py, CPython 3.15.2: the objects and the outside.

A value is None, a bool, an int, a str, a list, or an object of any other type. A type function, a container of choices, an action of the user, `repr()` of
an object and the like are any functions of the state outside: they may raise, and answer differently the next time. A parser does not change while it
parses. A str with the text of `SUPPRESS` is `SUPPRESS`.
-/

namespace PyLean.CoreLibs.ArgMod

open PyLean PyLean.CoreLibs.Cli

/-- `SUPPRESS`, :98. -/
def SUPPRESS : PStr := cs "==SUPPRESS=="

inductive Val (U : Type) where
  | none | bool (b : Bool) | int (n : Int) | str (s : PStr) | list (l : List (Val U)) | other (u : U)
  deriving Repr, Inhabited

/-- An exception: an `ArgumentError` with its `argument_name` and `message`; an `ArgumentTypeError` with its text; `SystemExit(code)`; another one of Python by its
class and text; one of the user. -/
inductive Exc (U : Type) where
  | arg (name : Option PStr) (msg : PStr)
  | argType (text : PStr)
  | exit (code : Int)
  | py (cls : String) (msg : PStr)
  | user (u : U)
  deriving DecidableEq, Repr

/-- `nargs`: None, `'?'`, `'*'`, `'+'`, `'...'`, `'A...'`, SUPPRESS, an int, or an object that is no int. -/
inductive NArgs where
  | one | opt | star | plus | rem | parser | sup | num (n : Int) | bad
  deriving DecidableEq, Repr
/-- `metavar`: None, a str, a tuple. -/
inductive Metavar where
  | none | str (s : PStr) | tuple (l : List PStr)
  deriving DecidableEq, Repr
/-- `choices`: None, a str, a list, tuple or the keys of a dict, or another container. -/
inductive Choices (U : Type) where
  | none | chars (s : PStr) | list (l : List (Val U)) | other (u : U)
/-- The class of an action, by its `__call__`. -/
inductive Kind (U : Type) where
  | store | storeConst | append | appendConst | count | help | version | parsers | extend | boolean | user (u : U)
  deriving DecidableEq, Repr

/-- An action. `id` is its identity. -/
structure Act (U : Type) where
  id : Nat := 0
  kind : Kind U := .store
  opts : List PStr := []
  dest : PStr := []
  nargs : NArgs := .one
  const : Val U := .none
  dflt : Val U := .none
  /-- None or a callable. -/
  type : Option U := none
  choices : Choices U := .none
  required : Bool := false
  help : Option PStr := none
  metavar : Metavar := .none
  deprecated : Bool := false
  /-- `neg_option_strings` of a `BooleanOptionalAction`. -/
  neg : List PStr := []
  /-- `version` of a `_VersionAction`. -/
  version : Option PStr := none
  /-- `_name_parser_map` with the numbers of the parsers, and `_deprecated`, of a `_SubParsersAction`. -/
  subs : List (PStr × Nat) := []
  subDepr : List PStr := []

/-- A type function in the registry: `_identity`, or an object, None too. -/
inductive TyFn (U : Type) where
  | ident | obj (o : Option U)
structure Group (U : Type) where
  required : Bool := false
  acts : List (Act U)
structure Parser (U : Type) where
  id : Nat := 0
  chars : PStr := [45]
  acts : List (Act U) := []
  /-- `_option_string_actions`. -/
  optMap : List (PStr × Act U) := []
  /-- `_has_negative_number_optionals` is not empty. -/
  neg : Bool := false
  mutex : List (Group U) := []
  defaults : List (PStr × Val U) := []
  types : List (Option U × TyFn U) := [(none, .ident)]
  abbrev_ : Bool := true
  exitOnError : Bool := true
  suggest : Bool := true
  /-- `fromfile_prefix_chars`. -/
  fromfile : Option PStr := none

abbrev NS (U : Type) := List (PStr × Val U)
/-- `d[k] = v`: a new key goes to the end. -/
def put {K A : Type} [DecidableEq K] (k : K) (v : A) : List (K × A) → List (K × A)
  | [] => [(k, v)]
  | (k', v') :: l => if k' = k then (k', v) :: l else (k', v') :: put k v l
/-- The namespace; its attribute `_unrecognized_args`, if it is there; and everything outside. -/
structure St (ω U : Type) where
  ns : NS U := []
  unrec : Option (List PStr) := none
  ext : ω
abbrev M (ω U α : Type) := XM (Exc U) (St ω U) α
abbrev Op (ω U α : Type) := ω → Except (Exc U) α × ω
/-- A call of something outside. -/
def run {ω U α : Type} (f : Op ω U α) : M ω U α := fun s => ((f s.ext).1, { s with ext := (f s.ext).2 })
def peek {ω U : Type} : M ω U (St ω U) := fun s => (.ok s, s)
def change {ω U : Type} (f : St ω U → St ω U) : M ω U Unit := fun s => (.ok (), f s)

/-- Everything outside. -/
structure World (ω U : Type) where
  /-- `callable(o)`; `f(arg)` of a type function; `repr(o)`, `str(o)`, and `o.__name__` if it is there. -/
  callable : U → Bool
  call : U → PStr → Op ω U (Val U)
  repr : U → Op ω U PStr
  str : U → Op ω U PStr
  name : U → Op ω U (Option PStr)
  /-- `a is e or a == e` where another object is in one of the two. -/
  eq : Val U → Val U → Op ω U Bool
  /-- `v in c`, the items of `c`, `bool(c)` of another container. -/
  contains : U → Val U → Op ω U Bool
  elems : U → Op ω U (List (Val U))
  truth : U → Op ω U Bool
  /-- `copy.copy(o)`, `o.append(v)`, `o.extend(v)`, `o + 1`. -/
  copy : U → Op ω U (Val U)
  append : U → Val U → Op ω U Unit
  extend : U → Val U → Op ω U Unit
  add1 : U → Op ω U (Val U)
  /-- `a is b`. -/
  same : Val U → Val U → Bool
  /-- `difflib.get_close_matches(v, choices, 1)`: its item, if there is one. -/
  closest : PStr → List PStr → Option PStr
  /-- `\d`. -/
  digit : Nat → Bool
  /-- `isinstance(e, C)` for an exception of the user, and for one of Python that is not of the class `C` itself. -/
  isA : Exc U → String → Bool
  /-- The methods of the parser with this number: `error(msg)`, `_warning(msg)`, `print_help()`, `exit()`; the version text printed as by :1335-1338;
  `convert_arg_line_to_args(line)`. -/
  error : Nat → PStr → Op ω U Unit
  warning : Nat → PStr → Op ω U Unit
  printHelp : Nat → Op ω U Unit
  exit : Nat → Op ω U Unit
  printText : Nat → PStr → Op ω U Unit
  convert : Nat → PStr → Op ω U (List PStr)
  /-- `parser.version`. -/
  version : Nat → Op ω U PStr
  /-- `sys.argv[1:]`. -/
  argv : Op ω U (List PStr)
  /-- `open(name, encoding=..., errors=...)` and `read().splitlines()`; closing. -/
  openLines : PStr → Op ω U (List PStr)
  close : PStr → Op ω U Unit
  /-- `str(e)`. -/
  excText : Exc U → PStr
  /-- `action(parser, namespace, values, option_string)` of the user. -/
  action : U → Nat → Act U → Val U → Option PStr → M ω U Unit

/-! ### Small parts -/

def join (sep : PStr) : List PStr → PStr
  | [] => []
  | [a] => a
  | a :: l => a ++ sep ++ join sep l
def repr (s : PStr) : PStr := UnicodeObj.unicodeRepr s
def intText (n : Int) : PStr := cs (toString n)
def err {ω U α : Type} (cls msg : String) : M ω U α := raise (.py cls (cs msg))
/-- `'%s' % name`. -/
def nameText (n : Option PStr) : PStr := n.getD (cs "None")
/-- `str(ArgumentError)`, :932-938. -/
def argText : Option PStr → PStr → PStr
  | none, m => m
  | some n, m => cs "argument " ++ n ++ cs ": " ++ m

def setAttr {ω U : Type} (d : PStr) (v : Val U) : M ω U Unit := change fun s => { s with ns := put d v s.ns }
/-- `for x in l: f(x)`, with the results. -/
def mapX {E σ α β : Type} (f : α → XM E σ β) : List α → XM E σ (List β)
  | [] => pure []
  | x :: l => do
    let y ← f x
    let r ← mapX f l
    pure (y :: r)
def eachX {E σ α : Type} (f : α → XM E σ Unit) : List α → XM E σ Unit
  | [] => pure ()
  | x :: l => do
    f x
    eachX f l

section
variable {ω U : Type} (W : World ω U)

def isExc (e : Exc U) (c : String) : Bool := (match e with | .py k _ => k == c | _ => false) || W.isA e c
/-- A value with no other object in it. -/
def Val.plain : Val U → Bool
  | .other _ => false
  | .list l => go l
  | _ => true
where go : List (Val U) → Bool
  | [] => true
  | v :: l => v.plain && go l
/-- `a == b` for two such values. -/
def Val.same : Val U → Val U → Bool
  | .none, .none => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .bool a, .int b => (if a then 1 else 0) == b
  | .int a, .bool b => a == (if b then 1 else 0)
  | .str a, .str b => a == b
  | .list a, .list b => go a b
  | _, _ => false
where go : List (Val U) → List (Val U) → Bool
  | [], [] => true
  | a :: l, b :: m => a.same b && go l m
  | _, _ => false
/-- `a is b or a == b`, as the comparisons in a list or a dict do it. -/
def eqM (a b : Val U) : M ω U Bool := if a.plain ∧ b.plain then pure (a.same b) else if W.same a b then pure true else run (W.eq a b)
/-- `v in l`: the items in their order, up to the first that is equal. -/
def memM (v : Val U) : List (Val U) → M ω U Bool
  | [] => pure false
  | x :: l => do if ← eqM W v x then pure true else memM v l
def typeName : Val U → String
  | .none => "NoneType" | .bool _ => "bool" | .int _ => "int" | .str _ => "str" | .list _ => "list" | .other _ => "object"
/-- `str(v)`; the items of a list have their `repr`. -/
def reprM : Val U → M ω U PStr
  | .none => pure (cs "None")
  | .bool b => pure (cs (if b then "True" else "False"))
  | .int n => pure (intText n)
  | .str s => pure (repr s)
  | .list l => do pure (cs "[" ++ join (cs ", ") (← go l) ++ cs "]")
  | .other u => run (W.repr u)
where go : List (Val U) → M ω U (List PStr)
  | [] => pure []
  | v :: l => do
    let t ← reprM v
    pure (t :: (← go l))
def strM : Val U → M ω U PStr
  | .str s => pure s
  | .other u => run (W.str u)
  | v => reprM W v
/-- The items of `choices`. -/
def elems : Choices U → M ω U (List (Val U))
  | .none => err "TypeError" "'NoneType' object is not iterable"
  | .chars s => pure (s.map fun c => .str [c])
  | .list l => pure l
  | .other u => run (W.elems u)
def truth : Choices U → M ω U Bool
  | .none => pure false
  | .chars s => pure (decide (s ≠ []))
  | .list l => pure (!l.isEmpty)
  | .other u => run (W.truth u)
def isStr : Val U → Option PStr
  | .str s => some s
  | _ => none

/-- The error of `%` for two `%s` and a tuple of another length, Objects/unicode_format.c:110-112, 1094-1099. -/
def pairError (n : Nat) : String :=
  if n < 2 then "not enough arguments for format string (got " ++ toString n ++ ")" else "not all arguments converted during string formatting (required 2, got " ++ toString n ++ ")"
/-- `'%s[, %s]' % metavar`. -/
def pairText : List PStr → M ω U PStr
  | [x, y] => pure (x ++ cs "[, " ++ y ++ cs "]")
  | l => err "TypeError" (pairError l.length)
/-- `_get_action_name`, :898-918, for an action. -/
def actionName (a : Act U) : M ω U (Option PStr) :=
  let last : M ω U (Option PStr) :=
    if a.dest ≠ SUPPRESS then pure (some a.dest)
    else do
      if ← truth W a.choices then
        let l ← elems W a.choices
        let t ← mapX (strM W) l
        pure (some (cs "{" ++ join (cs ",") t ++ cs "}"))
      else pure none
  if a.opts ≠ [] then pure (some (join (cs "/") a.opts))
  else match a.metavar with
    | .none => last
    | .str m => if m = SUPPRESS then last else pure (some m)
    | .tuple l =>
      if a.nargs = .star ∧ l.length = 2 then do pure (some (← pairText l))
      else if a.nargs = .plus then do pure (some (← pairText l))
      else pure (some (join (cs ", ") l))
/-- `raise ArgumentError(action, msg)`, :928-930. -/
def argError {α : Type} (a : Act U) (msg : PStr) : M ω U α := do
  let n ← actionName W a
  raise (.arg n msg)
/-- `_get_action_name`, :898-918: None for None. -/
def nameOf : Option (Act U) → M ω U (Option PStr)
  | none => pure none
  | some a => actionName W a
/-- `raise ArgumentError(argument, msg)`, :928-930, also for None, as for the required arguments and groups, which name themselves in the message. -/
def errorOf {α : Type} (a : Option (Act U)) (msg : PStr) : M ω U α := do
  let n ← nameOf W a
  raise (.arg n msg)
end
end PyLean.CoreLibs.ArgMod
