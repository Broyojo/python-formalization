import PyLean.CoreLibs.Warn.Option
import PyLean.UnicodeObj.Repr

/-!
Formatting and showing a warning, Lib/_py_warnings.py (CPython 3.15.2): `_GlobalContext.__init__`
(:68-69), `showwarning` (:121-124), `formatwarning` (:127-130), `_showwarnmsg_impl` (:133-150, the
writing half), `_formatwarnmsg_impl` (:153-210), and `WarningMessage` (`__init__` :633-643,
`__str__` :645-649, `__repr__` :651-652).

These are pure-Python functions: Python/_warnings.c has no `formatwarning`, `showwarning` or
`WarningMessage` (it calls the Python ones through `_showwarnmsg`, and only when that cannot be
found prints with its own `show_warning`, a separate fallback printer, `ShowC.lean`).

Scope and environment:
* An argument is a Python object `O`: `None`, an exact `str`, an exact `int`, or another object
  (by id) whose operations are callbacks of `OEnv` that may raise: `format(o, '')` (an f-string
  field), `str(o)` (`%s`), `repr(o)` (`%r`), `bool(o)`, `o.__name__`, `o.strip()` and
  `o.write(text)`. A `str`'s operations are Python's (`repr` is `unicode_repr`, `strip` strips
  `str.isspace` characters); an `int`'s `str`/`format`/`repr` is its decimal form, raising the
  4300-digit `ValueError`; `None`, `str` and `int` have no `__name__`, `strip` (`None`, `int`) or
  `write`, giving the `AttributeError` CPython gives. A tuple (which `%` would unpack) is out of
  scope as the result of a `strip()` callback. Strs are Lean strings (no lone surrogates).
* `linecache` and `tracemalloc` are environment callbacks: `import linecache` and
  `linecache.getline(filename, lineno)` (returns an object), `import tracemalloc`,
  `tracemalloc.is_tracing()` (a bool) and `tracemalloc.get_object_traceback(source)` (`None` or a
  list of frames, each a `(filename, lineno)` pair of objects). Each can raise; every
  `except Exception` goes through the class relation `Hier` (`isA H e "Exception"`), so a
  `BaseException` that is not an `Exception` propagates, as in CPython.
* `_wm.WarningMessage`, `_wm._showwarnmsg_impl`, `_wm._formatwarnmsg` and `_wm.formatwarning` are
  the module's originals (`Context.lean` models replaced ones), and `_wm._get_context()` is given
  by the current context's class (`CtxCls`) and `log` (`LogV`). `sys.stderr` is a read that can raise (deleted).
-/

namespace PyLean.CoreLibs.Warn.Fmt

open PyLean PyLean.CoreLibs.Warn

/-- A Python object as these bodies see it. -/
inductive O where
  | none
  | str (s : String)
  | int (i : Int)
  | obj (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The operations the bodies apply to another object (`O.obj id`), each a callback. -/
structure OEnv where
  /-- `format(o, '')`, an f-string field -/
  fmt : Nat → Py String
  /-- `str(o)`, a `%s` field -/
  str : Nat → Py String
  /-- `repr(o)`, a `%r` field -/
  repr : Nat → Py String
  /-- `bool(o)` -/
  truth : Nat → Py Bool
  /-- `o.__name__` -/
  name : Nat → Py O
  /-- `o.strip()` -/
  strip : Nat → Py O
  /-- `o.write(text)`, its result ignored -/
  write : Nat → String → Py Unit

/-- `_MAX_STR_DIGITS_ERROR_FMT_TO_STR`, Objects/longobject.c, at the default limit. -/
def intStrLimitMsg : String :=
  "Exceeds the limit (4300 digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit"

/-- `str(i)` of an int: more than 4300 digits (sign excluded) raise `ValueError`
(`long_to_decimal_string_internal`, Objects/longobject.c). -/
def intStr (i : Int) : Py String :=
  if (Nat.toDigits 10 i.natAbs).length > 4300 then .error (.valueError intStrLimitMsg)
  else .ok (toString i)

/-- `repr(s)` of a str: `unicode_repr` (Objects/unicodeobject.c). -/
def reprS (s : String) : String :=
  String.ofList ((UnicodeObj.unicodeRepr (s.toList.map Char.toNat)).map Char.ofNat)

def attrErr (tp a : String) : PyExc := .named "AttributeError" s!"'{tp}' object has no attribute '{a}'"

/-- The type name of a builtin object, for the `AttributeError` messages. -/
def tpName : O → String
  | .none => "NoneType"
  | .str _ => "str"
  | .int _ => "int"
  | .obj _ => "object"

def fmtO (E : OEnv) : O → Py String
  | .none => .ok "None"
  | .str s => .ok s
  | .int i => intStr i
  | .obj k => E.fmt k

def strO (E : OEnv) : O → Py String
  | .none => .ok "None"
  | .str s => .ok s
  | .int i => intStr i
  | .obj k => E.str k

def reprO (E : OEnv) : O → Py String
  | .none => .ok "None"
  | .str s => .ok (reprS s)
  | .int i => intStr i
  | .obj k => E.repr k

def truthO (E : OEnv) : O → Py Bool
  | .none => .ok false
  | .str s => .ok (!s.isEmpty)
  | .int i => .ok (i != 0)
  | .obj k => E.truth k

def nameO (E : OEnv) : O → Py O
  | .obj k => E.name k
  | o => .error (attrErr (tpName o) "__name__")

/-- `str.isspace` characters (exact), `Option.lean`'s `pySpace`. -/
def stripS (s : String) : String := String.ofList (pyStrip s.toList)

def stripO (E : OEnv) : O → Py O
  | .str s => .ok (.str (stripS s))
  | .obj k => E.strip k
  | o => .error (attrErr (tpName o) "strip")

def writeO (E : OEnv) : O → String → Py Unit
  | .obj k, t => E.write k t
  | o, _ => .error (attrErr (tpName o) "write")

/-! ## `WarningMessage`, :628-652 -/

/-- A `WarningMessage`: its eight attributes and `_category_name`. -/
structure WM where
  message : O
  category : O
  filename : O
  lineno : O
  file : O
  line : O
  source : O
  module : O
  catName : O
  deriving DecidableEq, Repr

/-- `WarningMessage.__init__`, :633-643: the eight stores, then
`self._category_name = category.__name__ if category else None` (:643), whose `bool(category)` and
`__name__` can raise. -/
def wmInit (E : OEnv) (message category filename lineno : O) (file line source module : O := .none) :
    Py WM := do
  let cn ← if (← truthO E category) then nameO E category else pure O.none
  return { message, category, filename, lineno, file, line, source, module, catName := cn }

/-- `WarningMessage.__str__`, :645-649: one `%` format, its six fields converted left to right
(`%r`, `%r`, `%r`, `%r`, `%s`, `%r`), the first that raises propagating. -/
def wmStr (E : OEnv) (m : WM) : Py String := do
  let a ← reprO E m.message
  let b ← reprO E m.catName
  let c ← reprO E m.module
  let d ← reprO E m.filename
  let e ← strO E m.lineno
  let f ← reprO E m.line
  return "{message : " ++ a ++ ", category : " ++ b ++ ", module : " ++ c ++ ", filename : " ++ d ++
    ", lineno : " ++ e ++ ", line : " ++ f ++ "}"

/-- `WarningMessage.__repr__`, :651-652: `f'<{type(self).__qualname__} {self}>'`, where `{self}`
is `format(self, '')` (`object.__format__`, i.e. `str(self)`: `__str__` above unless a subclass
overrides it, given as `selfStr`). -/
def wmRepr (qualname : String) (selfStr : Py String) : Py String := do
  let s ← selfStr
  return "<" ++ qualname ++ " " ++ s ++ ">"

/-! ## `_formatwarnmsg_impl`, :153-210 -/

/-- The environment of `_formatwarnmsg_impl`. -/
structure FEnv where
  E : OEnv
  /-- the exception class relation, for `except Exception` -/
  H : Hier
  /-- `import linecache` -/
  lcImport : Py Unit
  /-- `linecache.getline(filename, lineno)` -/
  getline : O → O → Py O
  /-- `import tracemalloc` -/
  tmImport : Py Unit
  /-- `tracemalloc.is_tracing()` -/
  isTracing : Py Bool
  /-- `tracemalloc.get_object_traceback(source)`: `None` or the frames `(filename, lineno)` -/
  getTb : O → Py (Option (List (O × O)))

/-- The local `linecache` after :157-167: never bound (`msg.line` was given), `None` (the import
or `getline` raised an `Exception`), or the module. -/
inductive LC where
  | unbound
  | none
  | mod
  deriving DecidableEq, Repr

def unboundLC : PyExc :=
  .named "UnboundLocalError" "cannot access local variable 'linecache' where it is not associated with a value"

/-- `try: <body> except Exception: <handler>` -/
def tryExc {α : Type} (H : Hier) (body : Py α) (handler : α) : Py α :=
  match body with
  | .ok a => .ok a
  | .error e => if isA H e "Exception" then .ok handler else .error e

/-- `if line: line = line.strip(); s += prefix + "%s\n" % line`, :168-170 and :204-206. -/
def addLine (E : OEnv) (pfx s : String) (line : O) : Py String := do
  if ← truthO E line then
    let l ← stripO E line
    let t ← strO E l
    return s ++ pfx ++ t ++ "\n"
  else return s

/-- :197-203: `try: if linecache is not None: line = linecache.getline(frame.filename,
frame.lineno) else: line = None except Exception: line = None`; reading the unbound local raises
`UnboundLocalError`. -/
def frameLineM (F : FEnv) (lc : LC) (fr : O × O) : Py O :=
  tryExc F.H (match lc with
      | .mod => F.getline fr.1 fr.2
      | .none => .ok O.none
      | .unbound => .error unboundLC) O.none

/-- One frame of the traceback loop, :193-206. -/
def tbFrame (F : FEnv) (lc : LC) (s : String) (fr : O × O) : Py String := do
  let x ← strO F.E fr.1
  let y ← strO F.E fr.2
  let s := s ++ "  File \"" ++ x ++ "\", lineno " ++ y ++ "\n"
  let line ← frameLineM F lc fr
  addLine F.E "    " s line

def tbLoop (F : FEnv) (lc : LC) : String → List (O × O) → Py String
  | s, [] => .ok s
  | s, fr :: frs => do
    let s ← tbFrame F lc s fr
    tbLoop F lc s frs

/-- :157-167: `msg.line`, or (`msg.line` is `None`) `import linecache` and
`linecache.getline(msg.filename, msg.lineno)` under `except Exception: line = None; linecache =
None`; with the local `linecache` it leaves. -/
def lineStep (F : FEnv) (m : WM) : Py (O × LC) :=
  match m.line with
  | .none =>
    tryExc F.H ((F.lcImport.bind (fun _ => F.getline m.filename m.lineno)).map (fun l => (l, LC.mod)))
      (O.none, LC.none)
  | l => .ok (l, LC.unbound)

/-- :173-189: `import tracemalloc` under `except Exception`, then `not tracemalloc.is_tracing()`
and `tracemalloc.get_object_traceback(msg.source)` under `except Exception`; both handlers give
`suggest_tracemalloc = False; tb = None`. -/
def tmStep (F : FEnv) (src : O) : Py (Bool × Option (List (O × O))) :=
  match F.tmImport with
  | .error e => if isA F.H e "Exception" then .ok (false, none) else .error e
  | .ok () => tryExc F.H (do
      let t ← F.isTracing
      let tb ← F.getTb src
      pure (!t, tb)) (false, none)

def formatImpl (F : FEnv) (m : WM) : Py String := do
  -- :154
  let category ← nameO F.E m.category
  -- :155, the f-string's fields in order
  let a ← fmtO F.E m.filename
  let b ← fmtO F.E m.lineno
  let c ← fmtO F.E category
  let d ← fmtO F.E m.message
  let s := a ++ ":" ++ b ++ ": " ++ c ++ ": " ++ d ++ "\n"
  -- :157-167
  let (line, lc) ← lineStep F m
  -- :168-170
  let s ← addLine F.E "  " s line
  -- :172
  if m.source = .none then return s
  -- :173-189
  let (sugg, tb) ← tmStep F m.source
  match tb with
  | some frames =>
    -- :191-206
    tbLoop F lc (s ++ "Object allocated at (most recent call last):\n") frames
  | none =>
    if sugg then
      -- :207-209, `{category}` formatted again
      let c' ← fmtO F.E category
      return s ++ c' ++ ": Enable tracemalloc to get the object allocation traceback\n"
    else return s

/-- `formatwarning`, :127-130: `WarningMessage(message, category, filename, lineno, None, line)`,
then `_formatwarnmsg_impl`. -/
def formatwarning (F : FEnv) (message category filename lineno : O) (line : O := .none) : Py String := do
  let m ← wmInit F.E message category filename lineno .none line
  formatImpl F m

/-! ## Showing: `_showwarnmsg_impl` and `showwarning` -/

/-- `context.log` of the current context: `None`, a list (by id), or never set. -/
inductive LogV where
  | none
  | list (r : Nat)
  | missing
  deriving DecidableEq, Repr

/-- `_GlobalContext.__init__`, :68-69: `self.log = None`; it does not call `_Context.__init__`
(whose `self._filters = filters` would fail against the `_filters` property, :71-80). -/
def globalCtxInit : LogV := .none

/-- What `_showwarnmsg_impl` did with the message. -/
inductive Shown where
  /-- appended to the context's log (`_record_warning`, :63-64) -/
  | logged (r : Nat) (m : WM)
  /-- `file.write(text)` returned -/
  | wrote (file : O) (text : String)
  /-- `file.write(text)` raised `OSError`, swallowed (:148-150) -/
  | swallowed (file : O) (text : String) (e : PyExc)
  /-- `sys.stderr` is `None` (:142-144) -/
  | lost
  deriving DecidableEq, Repr

/-- The class of the current context `_wm._get_context()` (:89-95): the module's
`_global_context`, a `_GlobalContext` (:67-83), when context-aware warnings are off
(`sys.flags.context_aware_warnings`, :49) or no context is set; otherwise what the context variable
holds, which `catch_warnings` sets to `old.copy()` (:103-108), always a `_Context` (:57-61). The
class name is what a missing `log` attribute's `AttributeError` names. -/
inductive CtxCls where
  | glob
  | ctx
  deriving DecidableEq, Repr

def CtxCls.name : CtxCls → String
  | .glob => "_GlobalContext"
  | .ctx => "_Context"

structure SEnv where
  F : FEnv
  /-- the class of `_wm._get_context()` -/
  cls : CtxCls
  /-- `_wm._get_context().log` -/
  log : LogV
  /-- reading `sys.stderr` -/
  stderr : Py O

/-- :145-150: `text = _wm._formatwarnmsg(msg)` (outside the `try`), then `file.write(text)` under
`except OSError: pass`. -/
def writeTo (S : SEnv) (m : WM) (file : O) : Py Shown := do
  let text ← formatImpl S.F m
  match writeO S.F.E file text with
  | .ok () => return .wrote file text
  | .error e => if isA S.F.H e "OSError" then return .swallowed file text e else throw e

/-- `_showwarnmsg_impl(msg)`, :133-150, with the original `_formatwarnmsg`/`formatwarning`. -/
def showImpl (S : SEnv) (m : WM) : Py Shown :=
  match S.log with
  -- :135-137
  | .list r => .ok (.logged r m)
  -- `context.log` (:135) on a context whose `log` was deleted
  | .missing => .error (attrErr S.cls.name "log")
  | .none =>
    -- :138-144
    if m.file = .none then do
      let f ← S.stderr
      if f = .none then return .lost
      writeTo S m f
    else writeTo S m m.file

/-- `showwarning`, :121-124. -/
def showwarning (S : SEnv) (message category filename lineno : O) (file line : O := .none) : Py Shown := do
  let m ← wmInit S.F.E message category filename lineno file line
  showImpl S m

end PyLean.CoreLibs.Warn.Fmt
