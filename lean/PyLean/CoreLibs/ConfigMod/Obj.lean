import PyLean.CoreLibs.Cli.Steps
import PyLean.UnicodeObj.TextCase

/-!
Lib/configparser.py, CPython 3.15.2: the values, the exceptions and the state.

A parser is a value `St`: its dicts, and `ext`, everything outside it. A call of something outside (`optionxform`, a file, `str()` of an object, an
interpolation of the user) is any function of the whole state that gives a value or an exception and changes `ext` alone.
-/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli

def ofStr (s : PStr) : String := String.ofList (s.map Char.ofNat)
/-- A Python object. `getter c` is `functools.partial(parser._get_conv, conv=c)`, `list` a list of str,
`proxy i` the `SectionProxy` with this number, `other` any object of another type. -/
inductive Obj (U : Type) where
  | none
  | bool (b : Bool)
  | int (n : Int)
  | str (s : PStr)
  | unnamed
  | list (l : List PStr)
  | getter (conv : Obj U)
  | proxy (id : Nat)
  | other (u : U)
  deriving DecidableEq, Repr
/-- The exception classes of the module. -/
inductive Cls where
  | error | noSection | dupSection | dupOption | noOption | interpolation | missingOption | syntax | depth | parsing | missingHeader | multiline
  | unnamedDisabled | invalidWrite
  deriving DecidableEq, Repr
def Cls.name : Cls → String
  | .error => "Error" | .noSection => "NoSectionError" | .dupSection => "DuplicateSectionError" | .dupOption => "DuplicateOptionError"
  | .noOption => "NoOptionError" | .interpolation => "InterpolationError" | .missingOption => "InterpolationMissingOptionError"
  | .syntax => "InterpolationSyntaxError" | .depth => "InterpolationDepthError" | .parsing => "ParsingError"
  | .missingHeader => "MissingSectionHeaderError" | .multiline => "MultilineContinuationError"
  | .unnamedDisabled => "UnnamedSectionDisabledError" | .invalidWrite => "InvalidWriteError"
/-- An exception of the module: `message`, `args`, the other attributes in the order in which they are set, and `errors` of a ParsingError. -/
structure Err (U : Type) where
  cls : Cls
  message : Obj U
  args : List (Obj U)
  attrs : List (String × Obj U) := []
  errors : List (Obj U × Obj U) := []
  deriving DecidableEq, Repr
/-- An exception: of the module, `KeyError(o)`, or any other one. -/
inductive Exc (U : Type) where
  | cfg (e : Err U)
  | key (o : Obj U)
  | py (e : PyExc)
  deriving DecidableEq, Repr
instance {E A : Type} [DecidableEq E] [DecidableEq A] : DecidableEq (Except E A)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

/-- A dict of options. -/
abbrev Dict (U : Type) := List (PStr × Obj U)
/-- `d[k] = v`: a new key goes to the end. -/
def put {K A : Type} [DecidableEq K] (k : K) (v : A) : List (K × A) → List (K × A)
  | [] => [(k, v)]
  | (k', v') :: l => if k' = k then (k', v) :: l else (k', v') :: put k v l
/-- `del d[k]`. -/
def del {K A : Type} [DecidableEq K] (k : K) (l : List (K × A)) : List (K × A) := l.filter fun p => decide (p.1 ≠ k)
/-- `d.update(e)`. -/
def update {K A : Type} [DecidableEq K] (d e : List (K × A)) : List (K × A) := e.foldl (fun d p => put p.1 p.2 d) d
/-- A `SectionProxy`: its identity, its name, and what its attributes `get...` have for `_impl`. -/
structure Proxy (U : Type) where
  id : Nat
  name : Obj U
  getters : List (PStr × Obj U)
  deriving DecidableEq, Repr
/-- The value of `_interpolation`. -/
inductive Interp where | plain | basic | extended | user
  deriving DecidableEq, Repr
/-- A parser: `_sections`, `_defaults`, `_proxies`, `_converters._data`, its own attributes `get...`, `_interpolation`; and all else. -/
structure St (ω U : Type) where
  sections : List (Obj U × Dict U) := []
  defaults : Dict U := []
  proxies : List (Obj U × Proxy U) := []
  convs : List (PStr × Obj U) := []
  attrs : List (PStr × Obj U) := []
  interp : Interp := .plain
  /-- How many proxies were made. -/
  count : Nat := 0
  ext : ω
  deriving DecidableEq, Repr
abbrev M (ω U : Type) := XM (Exc U) (St ω U)
abbrev Op (ω U α : Type) := St ω U → Except (Exc U) α × ω
/-- A call of something outside. -/
def run {ω U α : Type} (f : Op ω U α) : M ω U α := fun s => ((f s).1, { s with ext := (f s).2 })
def peek {ω U : Type} : M ω U (St ω U) := fun s => (.ok s, s)
def change {ω U : Type} (f : St ω U → St ω U) : M ω U Unit := fun s => (.ok (), f s)

/-- Everything outside. `F` are the open files and iterables, `I` the iterators. -/
structure World (ω U F I : Type) where
  /-- `repr(o)`, `str(o)`, `format(o, '2d')`, `'%d' % o`, `bool(o)` for an object of another type; the name of its type, `str(type(o))`;
  `s in o`; `'\n'.join(o)` if it is a list. -/
  repr : U → Op ω U PStr
  str : U → Op ω U PStr
  fmt2 : U → Op ω U PStr
  dec : U → Op ω U PStr
  truth : U → Op ω U Bool
  typeName : U → String
  typeText : U → String
  contains : U → PStr → Op ω U Bool
  join : U → Option (Op ω U PStr)
  /-- `self.optionxform(o)`, which gives a str. -/
  xform : Obj U → Op ω U PStr
  /-- The next line of a file, none at its end; `f.name`; `f.write(s)`. -/
  line : F → Op ω U (Option PStr)
  fileName : F → Op ω U (Obj U)
  write : F → PStr → Op ω U Unit
  /-- `open(name, encoding=enc)`, `f.__exit__`, `io.text_encoding(enc)`, `os.fspath(name)`, `isinstance(o, bytes)`, `isinstance(o, os.PathLike)`. -/
  open_ : Obj U → Obj U → Op ω U F
  exit : F → Op ω U Unit
  textEncoding : Obj U → Op ω U (Obj U)
  fspath : U → Op ω U (Obj U)
  isBytes : U → Bool
  isPath : U → Bool
  /-- `iter(o)` and `iter(o.items())`; the next object, the next pair. -/
  iter : Obj U → Op ω U I
  items : Obj U → Op ω U I
  next : I → Op ω U (Option (Obj U))
  nextPair : I → Op ω U (Option (Obj U × Obj U))
  /-- An interpolation of the user: `before_get(parser, section, option, value, defaults)`, and `before_set`, `before_read`, `before_write` without the last. -/
  beforeGet : Obj U → Obj U → Obj U → List (Dict U) → Op ω U (Obj U)
  beforeSet : Obj U → Obj U → Obj U → Op ω U (Obj U)
  beforeRead : Obj U → Obj U → Obj U → Op ω U (Obj U)
  beforeWrite : Obj U → Obj U → Obj U → Op ω U (Obj U)
  /-- `type(parser).__name__`. -/
  className : String
  /-- `f(o)` for any object `f`; the attributes `get...` of the class of the parser. -/
  call : Obj U → Obj U → Op ω U (Obj U)
  /-- `int(o)` and `float(o)`: two calls, with any value. -/
  int : Obj U → Op ω U (Obj U)
  float : Obj U → Op ω U (Obj U)
  classAttr : PStr → Option (Obj U)
  /-- `dir(parser)`, and `callable(getattr(parser, name))`. -/
  dir : Op ω U (List PStr)
  callable : PStr → Op ω U Bool
  /-- `isinstance(e, C)` for an exception that is not of this module. -/
  isPy : String → PyExc → Bool
  fuel_isPy : ∀ c, isPy c .modelFuel = false

/-- The attributes of a parser that its methods read, and the regular expressions. -/
structure Conf (U : Type) where
  delims : List PStr := [cs "=", cs ":"]
  strip : PStr → PStr
  strict : Bool := true
  allowNoValue : Bool := false
  emptyLines : Bool := true
  dflt : Obj U := .str (cs "DEFAULT")
  booleans : List (PStr × Obj U) := [(cs "1", .bool true), (cs "yes", .bool true), (cs "true", .bool true), (cs "on", .bool true),
    (cs "0", .bool false), (cs "no", .bool false), (cs "false", .bool false), (cs "off", .bool false)]
  allowUnnamed : Bool := false
  /-- Whether the parser has the attribute `_allow_unnamed_section`: not while `__init__` reads the defaults, :698-700. No source is read then. -/
  ready : Bool := true
  /-- `SECTCRE.match(s)`: the group `header`. -/
  sect : PStr → Option PStr
  /-- `_optcre.match(s)`: the groups `option`, `vi` and `value`. -/
  opt : PStr → Option (PStr × Option PStr × Option PStr)

section
variable {ω U F I : Type} [DecidableEq U] (W : World ω U F I)

def fuel {α : Type} : M ω U α := raise (.py .modelFuel)
def fail {α : Type} (cls msg : String) : M ω U α := raise (.py (match cls with
  | "ValueError" => .valueError msg | "TypeError" => .typeError msg | "IndexError" => .indexError msg | c => .named c msg))
/-- `raise KeyError(o)`: nothing is asked of `o`. -/
def keyError {α : Type} (o : Obj U) : M ω U α := raise (.key o)
def cfg {α : Type} (m : M ω U (Err U)) : M ω U α := do let e ← m; raise (.cfg e)

def intText (n : Int) : PStr := cs (toString n)
def pad2 (s : PStr) : PStr := List.replicate (2 - s.length) 32 ++ s
def commas : List PStr → PStr
  | [] => []
  | [a] => a
  | a :: l => a ++ cs ", " ++ commas l
def typeName : Obj U → String
  | .none => "NoneType" | .bool _ => "bool" | .int _ => "int" | .str _ => "str" | .unnamed => "_UnnamedSection" | .list _ => "list"
  | .getter _ => "partial" | .proxy _ => "SectionProxy" | .other u => W.typeName u
/-- `str(type(o))`. -/
def typeText : Obj U → String
  | .unnamed => "<class 'configparser._UnnamedSection'>"
  | .getter _ => "<class 'functools.partial'>"
  | .proxy _ => "<class 'configparser.SectionProxy'>"
  | .other u => W.typeText u
  | o => "<class '" ++ typeName W o ++ "'>"
/-- `repr(o)`. That of a partial and of a proxy is no text of this model. -/
def reprM : Obj U → M ω U PStr
  | .none => pure (cs "None")
  | .bool b => pure (cs (if b then "True" else "False"))
  | .int n => pure (intText n)
  | .str s => pure (UnicodeObj.unicodeRepr s)
  | .unnamed => pure (cs "<UNNAMED_SECTION>")
  | .list l => pure (cs "[" ++ commas (l.map UnicodeObj.unicodeRepr) ++ cs "]")
  | .getter _ => pure (cs "functools.partial(...)")
  | .proxy _ => pure (cs "<Section: ...>")
  | .other u => run (W.repr u)
/-- `str(o)`. -/
def strM : Obj U → M ω U PStr
  | .str s => pure s
  | .other u => run (W.str u)
  | o => reprM W o
/-- `format(o, '2d')`. -/
def fmt2 : Obj U → M ω U PStr
  | .int n => pure (pad2 (intText n))
  | .bool b => pure (pad2 (intText (if b then 1 else 0)))
  | .str _ => fail "ValueError" "Unknown format code 'd' for object of type 'str'"
  | .other u => run (W.fmt2 u)
  | o => fail "TypeError" ("unsupported format string passed to " ++ typeName W o ++ ".__format__")
/-- The name of the type with that of its module, unless it is a builtin one. -/
def fullName : Obj U → String
  | .unnamed => "configparser._UnnamedSection" | .getter _ => "functools.partial" | .proxy _ => "configparser.SectionProxy" | o => typeName W o
/-- `'%d' % o`, for the argument number `k`. -/
def decM (k : Nat) : Obj U → M ω U PStr
  | .int n => pure (intText n)
  | .bool b => pure (intText (if b then 1 else 0))
  | .other u => run (W.dec u)
  | o => fail "TypeError" ("format argument " ++ toString k ++ ": %d requires a real number, not " ++ fullName W o)
/-- `bool(o)`. -/
def truth : Obj U → M ω U Bool
  | .none => pure false
  | .bool b => pure b
  | .int n => pure (decide (n ≠ 0))
  | .str s => pure (decide (s ≠ []))
  | .list l => pure (decide (l ≠ []))
  | .other u => run (W.truth u)
  | _ => pure true
def noAttr {α : Type} (o : Obj U) (name : String) : M ω U α :=
  fail "AttributeError" ("'" ++ typeName W o ++ "' object has no attribute '" ++ name ++ "'")

/-- `self._allow_unnamed_section` before `__init__` has set it. -/
def notYet {α : Type} : M ω U α := fail "AttributeError" ("'" ++ W.className ++ "' object has no attribute '_allow_unnamed_section'")

/-- The classes of an exception. -/
def Cls.bases : Cls → List String
  | .error => ["Error"]
  | .missingOption => ["InterpolationMissingOptionError", "InterpolationError", "Error"]
  | .syntax => ["InterpolationSyntaxError", "InterpolationError", "Error"]
  | .depth => ["InterpolationDepthError", "InterpolationError", "Error"]
  | .missingHeader => ["MissingSectionHeaderError", "ParsingError", "Error"]
  | .multiline => ["MultilineContinuationError", "ParsingError", "Error"]
  | c => [c.name, "Error"]
/-- `isinstance(e, cls)`, for a class other than Exception and BaseException. -/
def isA (cls : String) : Exc U → Bool
  | .cfg e => e.cls.bases.contains cls
  | .key _ => cls = "KeyError" || cls = "LookupError"
  | .py e => W.isPy cls e

/-! ### The exceptions, :176-386 -/

/-- `Error.__init__`, :179-181. -/
def errInit (cls : Cls) (msg : Obj U) : Err U := { cls, message := msg, args := [msg] }
def Err.attr (e : Err U) (k : String) (v : Obj U) : Err U := { e with attrs := put k v e.attrs }
def Err.withArgs (e : Err U) (a : List (Obj U)) : Err U := { e with args := a }
/-- `NoSectionError.__init__`, :192-195. -/
def noSectionError (sec : Obj U) : M ω U (Err U) := do
  let r ← reprM W sec
  return ((errInit .noSection (.str (cs "No section: " ++ r))).attr "section" sec).withArgs [sec]
/-- `["While reading from ", repr(source)]` and the line, :208-212 and :234-238. -/
def whileReading (source lineno : Obj U) : M ω U (List PStr) := do
  let r ← reprM W source
  if lineno ≠ .none then do
    let l ← fmt2 W lineno
    return [cs "While reading from ", r] ++ [cs " [line " ++ l ++ cs "]"]
  else return [cs "While reading from ", r]
/-- `DuplicateSectionError.__init__`, :206-221. -/
def dupSectionError (sec source lineno : Obj U) : M ω U (Err U) := do
  let r ← reprM W sec
  let msg := [r, cs " already exists"]
  let msg ← (if source ≠ .none then do
      let m ← whileReading W source lineno
      return m ++ [cs ": section "] ++ msg
    else return cs "Section " :: msg)
  return ((((errInit .dupSection (.str msg.flatten)).attr "section" sec).attr "source" source).attr "lineno" lineno).withArgs [sec, source, lineno]
/-- `DuplicateOptionError.__init__`, :231-248. -/
def dupOptionError (sec opt source lineno : Obj U) : M ω U (Err U) := do
  let o ← reprM W opt
  let r ← reprM W sec
  let msg := [o, cs " in section ", r, cs " already exists"]
  let msg ← (if source ≠ .none then do
      let m ← whileReading W source lineno
      return m ++ [cs ": option "] ++ msg
    else return cs "Option " :: msg)
  return (((((errInit .dupOption (.str msg.flatten)).attr "section" sec).attr "option" opt).attr "source" source).attr "lineno" lineno).withArgs
    [sec, opt, source, lineno]
/-- `NoOptionError.__init__`, :254-259. -/
def noOptionError (opt sec : Obj U) : M ω U (Err U) := do
  let o ← reprM W opt
  let r ← reprM W sec
  return (((errInit .noOption (.str (cs "No option " ++ o ++ cs " in section: " ++ r))).attr "option" opt).attr "section" sec).withArgs [opt, sec]
/-- `InterpolationError.__init__`, :265-269, for one of its classes. -/
def interpolationError (cls : Cls) (opt sec msg : Obj U) : Err U :=
  (((errInit cls msg).attr "option" opt).attr "section" sec).withArgs [opt, sec, msg]
/-- `InterpolationMissingOptionError.__init__`, :275-281. -/
def missingOptionError (opt sec rawval reference : Obj U) : M ω U (Err U) := do
  let o ← reprM W opt
  let r ← reprM W sec
  let k ← reprM W reference
  let v ← reprM W rawval
  let msg := cs "Bad value substitution: option " ++ o ++ cs " in section " ++ r ++ cs " contains an interpolation key " ++ k ++
    cs " which is not a valid option name. Raw value: " ++ v
  return ((interpolationError .missingOption opt sec (.str msg)).attr "reference" reference).withArgs [opt, sec, rawval, reference]
/-- `MAX_INTERPOLATION_DEPTH`, :171. -/
def maxDepth : Nat := 10
/-- `InterpolationDepthError.__init__`, :295-302. -/
def depthError (opt sec rawval : Obj U) : M ω U (Err U) := do
  let o ← reprM W opt
  let r ← reprM W sec
  let v ← reprM W rawval
  let msg := cs "Recursion limit exceeded in value substitution: option " ++ o ++ cs " in section " ++ r ++
    cs " contains an interpolation key which cannot be substituted in " ++ intText maxDepth ++ cs " steps. Raw value: " ++ v
  return (interpolationError .depth opt sec (.str msg)).withArgs [opt, sec, rawval]
/-- `f'\n\t[line {lineno:2d}]: {line!r}'`. -/
def lineText (lineno line : Obj U) : M ω U PStr := do
  let l ← fmt2 W lineno
  let r ← reprM W line
  return cs "\n\t[line " ++ l ++ cs "]: " ++ r
/-- `ParsingError.append`, :316-318: the pair is in `errors` before the text is made. The state is the exception and the parser. -/
def appendErr (lineno line : Obj U) : XM (Exc U) (Err U × St ω U) Unit := fun (e, s) =>
  let e := { e with errors := e.errors ++ [(lineno, line)] }
  match lineText W lineno line s with
  | (.error x, s) => (.error x, (e, s))
  | (.ok t, s) => (match e.message with
    | .str m => (.ok (), ({ e with message := .str (m ++ t) }, s))
    | _ => (.error (.py (.typeError "~unsupported operand type(s) for +=")), (e, s)))
/-- `ParsingError.__init__`, :308-314, without `*args`, and with the two that `append` takes. -/
def parsingError (source : Obj U) (args : Option (Obj U × Obj U)) : M ω U (Err U) := do
  let r ← reprM W source
  let e := ((errInit .parsing (.str (cs "Source contains parsing errors: " ++ r))).attr "source" source).withArgs [source]
  match args with
  | none => return e
  | some (n, l) => fun s => match appendErr W n l (e, s) with
    | (.error x, (_, s)) => (.error x, s)
    | (.ok _, (e, s)) => (.ok e, s)
/-- The pairs of one of `others`, :323-325; `msgs` is `messages`. -/
def combineOne : List (Obj U × Obj U) → List PStr → XM (Exc U) (Err U × St ω U) (List PStr)
  | [], msgs => pure msgs
  | (n, l) :: ps, msgs => fun (e, s) =>
    let e := { e with errors := e.errors ++ [(n, l)] }
    match lineText W n l s with
    | (.error x, s) => (.error x, (e, s))
    | (.ok t, s) => combineOne ps (msgs ++ [t]) (e, s)
/-- The loop of :322-325 over the iterator `it`, which has at most `n` items. `next` gives the item and the iterator after it. -/
def combineAll {J : Type} (next : J → M ω U (Option (Err U × J))) : Nat → J → List PStr → XM (Exc U) (Err U × St ω U) (List PStr)
  | 0, _, _ => raise (.py .modelFuel)
  | n + 1, it, msgs => fun (e, s) => match next it s with
    | (.error x, s) => (.error x, (e, s))
    | (.ok none, s) => (.ok msgs, (e, s))
    | (.ok (some (o, it)), s) => (combineOne W o.errors msgs >>= combineAll next n it) (e, s)
/-- `ParsingError.combine`, :320-327, for a message that is a str. -/
def combine {J : Type} (next : J → M ω U (Option (Err U × J))) (n : Nat) (it : J) (msg : PStr) : XM (Exc U) (Err U × St ω U) Unit := do
  let msgs ← combineAll W next n it [msg]
  fun (e, s) => (.ok (), ({ e with message := .str msgs.flatten }, s))
def msgOf (e : Err U) : PStr := match e.message with | .str m => m | _ => []
/-- `raise e.combine(it)`. -/
def raiseCombined {J : Type} (next : J → M ω U (Option (Err U × J))) (n : Nat) (it : J) (e : Err U) : M ω U Unit := fun s =>
  match combine W next n it (msgOf e) (e, s) with
  | (.error x, (_, s)) => (.error x, s)
  | (.ok _, (e, s)) => (.error (.cfg e), s)
/-- `ParsingError._raise_all`, :330-336. An exception that is a StopIteration, wherever it comes from, is suppressed. -/
def raiseAll {J : Type} (next : J → M ω U (Option (Err U × J))) (n : Nat) (it : J) : M ω U Unit :=
  tryX (do
      match ← next it with
      | none => return ()
      | some (e, it) => raiseCombined W next n it e)
    fun x => if isA W "StopIteration" x then some (pure ()) else none
/-- The iterator over a list. -/
def nextErr (l : List (Err U)) : M ω U (Option (Err U × List (Err U))) := match l with
  | [] => pure none
  | e :: l => pure (some (e, l))
/-- `MissingSectionHeaderError.__init__`, :343-351, and `MultilineContinuationError.__init__`, :356-365. -/
def lineError (cls : Cls) (what : String) (file lineno line : Obj U) : M ω U (Err U) := do
  let f ← reprM W file
  let n ← decM W 2 lineno
  let l ← reprM W line
  return ((((errInit cls (.str (cs what ++ f ++ cs ", line: " ++ n ++ cs "\n" ++ l))).attr "source" file).attr "lineno" lineno).attr "line" line).withArgs
    [file, lineno, line]
def missingHeaderError (file lineno line : Obj U) : M ω U (Err U) := lineError W .missingHeader "File contains no section headers.\nfile: " file lineno line
def multilineError (file lineno line : Obj U) : M ω U (Err U) :=
  lineError W .multiline "Key without value continued with an indented line.\nfile: " file lineno line
/-- `UnnamedSectionDisabledError.__init__`, :371-372. -/
def unnamedDisabledError : Err U := errInit .unnamedDisabled (.str (cs "Support for UNNAMED_SECTION is disabled."))
/-- `InvalidWriteError.__init__`, :385-386. -/
def invalidWriteError (msg : Obj U) : Err U := errInit .invalidWrite msg
end
end PyLean.CoreLibs.ConfigMod
