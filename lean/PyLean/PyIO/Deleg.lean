import PyLean.PyIO.FileIO

/-!
The delegating members of `_BufferedIOMixin` (`Lib/_pyio.py:765-873`) and of
`TextIOWrapper` (:2057-2738): the bodies that pass a request on to the wrapped object
(`self._raw`, `self._buffer`), over an abstract object model.

Values are an abstract type `V` (identity is equality of `V`). Everything the bodies do
to an object is a field of `Env`: attribute lookup, calling, truth, `repr`, the
`codecs.getincrementalencoder` lookup and `import locale`. Each may run any Python code:
it answers a new state (the wrapper's attributes may change: re-entry; `world` holds
everything else) together with its value or exception. `x is None` is the pure test
`isNone`; `None`'s own attribute lookup (an `AttributeError`) is part of `getattr`.

Scope (stated): the exact classes (`BufferedReader`/`Writer`/`Random`/`RWPair` for the
mixin, `TextIOWrapper`), so `self.raw`, `self.buffer`, `self.name`, `self.closed`,
`self.encoding` and `self.flush` are the properties and methods of :835-844, :2182-2199,
:2255-2272; a class's `__module__` and `__qualname__` are `str`s.
-/

namespace PyLean.PyIO.Dlg

/-- An exception: its class, `str()`, and the names of the classes it is an instance of
(for `except C:`). -/
structure Exc where
  cls : String
  msg : String
  mro : List String
  deriving Repr, DecidableEq, Inhabited

/-- `isinstance(e, C)` for the class named `c`. -/
def Exc.isa (e : Exc) (c : String) : Bool := e.mro.contains c

abbrev R (α : Type) := Except Exc α

/-- The wrapper's attributes the bodies read or write. `inner` is `_raw` for the mixin
and `_buffer` for `TextIOWrapper`; `mode` is `TextIOWrapper`'s instance attribute
(`none` while unset: the class has none). -/
structure W (V : Type) where
  inner : V
  seekable : V
  telling : V
  encoding : V
  errors : V
  encoder : V
  mode : Option V

/-- The state: the wrapper's attributes and the rest of the world. -/
structure S (V σ : Type) where
  w : W V
  world : σ

/-- The object protocol; every field but `none`, `isNone` and `ofStr` runs arbitrary
code. -/
structure Env (V σ : Type) where
  /-- the `None` object, and `x is None` -/
  none : V
  isNone : V → Bool
  /-- a `str` object -/
  ofStr : String → V
  /-- `obj.attr` -/
  getattr : V → String → S V σ → S V σ × R V
  /-- `f(*args)` -/
  call : V → List V → S V σ → S V σ × R V
  /-- `bool(x)` (as `not x` and `if x:` take it) -/
  truth : V → S V σ → S V σ × R Bool
  /-- `repr(x)` (a `__repr__` returning a non-`str` is its `TypeError`) -/
  repr : V → S V σ → S V σ × R String
  /-- `codecs.getincrementalencoder(encoding)` -/
  getIncEnc : V → S V σ → S V σ × R V
  /-- `import locale` inside a function -/
  importLocale : S V σ → S V σ × R V

variable {V σ : Type}

/-- Run `k` on the value of `p`, propagating its exception with the state it left. -/
def bnd {α β : Type} (p : S V σ × R α) (k : S V σ → α → S V σ × R β) : S V σ × R β :=
  match p with
  | (s, .error e) => (s, .error e)
  | (s, .ok a) => k s a

/-- `obj.m()`: the lookup, then the call with no argument. -/
def callMethod (env : Env V σ) (obj : V) (m : String) (args : List V) (s : S V σ) :
    S V σ × R V :=
  bnd (env.getattr obj m s) (fun s f => env.call f args s)

/-! ## `_BufferedIOMixin` -/

namespace Mix

/-- `__init__(raw)` (:774-775): `self._raw = raw`. -/
def init (s : S V σ) (raw : V) : S V σ := { s with w := { s.w with inner := raw } }

/-- The `closed` property (:839-840): `self.raw.closed`. -/
def closed (env : Env V σ) (s : S V σ) : S V σ × R V := env.getattr s.w.inner "closed" s

/-- The `name` property (:843-844). -/
def name (env : Env V σ) (s : S V σ) : S V σ × R V := env.getattr s.w.inner "name" s

/-- The `mode` property (:847-848). -/
def mode (env : Env V σ) (s : S V σ) : S V σ × R V := env.getattr s.w.inner "mode" s

/-- `fileno()` (:869-870): `self.raw.fileno()`. -/
def fileno (env : Env V σ) (s : S V σ) : S V σ × R V := callMethod env s.w.inner "fileno" [] s

/-- `isatty()` (:872-873). -/
def isatty (env : Env V σ) (s : S V σ) : S V σ × R V := callMethod env s.w.inner "isatty" [] s

/-- `__getstate__()` (:850-851), for the class whose `__name__` is `cls`. -/
def getstate (cls : UnicodeObj.Str) : R Unit :=
  .error ⟨"TypeError", "cannot pickle " ++ FIO.strOf (UnicodeObj.unicodeRepr cls) ++ " object",
    ["TypeError", "Exception", "BaseException"]⟩

/-- `__repr__()` (:853-861) for the class `modname.clsname`. -/
def repr (env : Env V σ) (modname clsname : String) (s : S V σ) : S V σ × R String :=
  -- :856-859 `try: name = self.name except AttributeError: return "<{}.{}>"...`
  match name env s with
  | (s, .error e) =>
    if e.isa "AttributeError" then (s, .ok ("<" ++ modname ++ "." ++ clsname ++ ">"))
    else (s, .error e)
  | (s, .ok n) =>
    -- :860-861 `"<{}.{} name={!r}>".format(modname, clsname, name)`
    match env.repr n s with
    | (s, .error e) => (s, .error e)
    | (s, .ok r) => (s, .ok ("<" ++ modname ++ "." ++ clsname ++ " name=" ++ r ++ ">"))

end Mix

/-- `_dealloc_warn(source)` of the mixin (:863-865) and of `TextIOWrapper` (:2735-2737):
`if dealloc_warn := getattr(inner, "_dealloc_warn", None): dealloc_warn(source)`. -/
def deallocWarn (env : Env V σ) (source : V) (s : S V σ) : S V σ × R Unit :=
  -- `getattr(obj, name, None)` answers `None` for an `AttributeError` (any subclass)
  let g : S V σ × R (Option V) := match env.getattr s.w.inner "_dealloc_warn" s with
    | (s, .error e) => if e.isa "AttributeError" then (s, .ok none) else (s, .error e)
    | (s, .ok v) => (s, .ok (some v))
  match g with
  | (s, .error e) => (s, .error e)
  -- `None` is false, without calling anything
  | (s, .ok none) => (s, .ok ())
  | (s, .ok (some v)) =>
    match env.truth v s with
    | (s, .error e) => (s, .error e)
    | (s, .ok false) => (s, .ok ())
    | (s, .ok true) =>
      match env.call v [source] s with
      | (s, .error e) => (s, .error e)
      | (s, .ok _) => (s, .ok ())

/-! ## `TextIOWrapper` -/

namespace TW

/-- The `closed` property (:2266-2268): `self.buffer.closed`. -/
def closed (env : Env V σ) (s : S V σ) : S V σ × R V := env.getattr s.w.inner "closed" s

/-- The `name` property (:2270-2272). -/
def name (env : Env V σ) (s : S V σ) : S V σ × R V := env.getattr s.w.inner "name" s

/-- `flush()` (:2255-2257): `self.buffer.flush(); self._telling = self._seekable`. -/
def flush (env : Env V σ) (s : S V σ) : S V σ × R Unit :=
  match callMethod env s.w.inner "flush" [] s with
  | (s, .error e) => (s, .error e)
  | (s, .ok _) => ({ s with w := { s.w with telling := s.w.seekable } }, .ok ())

/-- `close()` (:2259-2264). -/
def close (env : Env V σ) (s : S V σ) : S V σ × R Unit :=
  -- `if self.buffer is not None and not self.closed:`
  if env.isNone s.w.inner then (s, .ok ()) else
  match closed env s with
  | (s, .error e) => (s, .error e)
  | (s, .ok c) =>
  match env.truth c s with
  | (s, .error e) => (s, .error e)
  | (s, .ok true) => (s, .ok ())
  | (s, .ok false) =>
    -- `try: self.flush() finally: self.buffer.close()` (`self.buffer` read again)
    let (s, rf) := flush env s
    match callMethod env s.w.inner "close" [] s with
    | (s, .error e) => (s, .error e)
    | (s, .ok _) => (s, rf)

/-- `detach()` (:2514-2520). -/
def detach (env : Env V σ) (s : S V σ) : S V σ × R V :=
  if env.isNone s.w.inner then
    (s, .error ⟨"ValueError", "buffer is already detached", ["ValueError", "Exception", "BaseException"]⟩)
  else
  match flush env s with
  | (s, .error e) => (s, .error e)
  | (s, .ok ()) =>
    -- `buffer = self._buffer; self._buffer = None; return buffer`
    ({ s with w := { s.w with inner := env.none } }, .ok s.w.inner)

/-- `__repr__()` (:2164-2179) for the class `modname.qualname`. -/
def repr (env : Env V σ) (modname qualname : String) (s : S V σ) : S V σ × R String :=
  let res := "<" ++ modname ++ "." ++ qualname
  -- :2167-2172 `name`: an `AttributeError` skips it
  let r1 : S V σ × R String := match name env s with
    | (s, .error e) => if e.isa "AttributeError" then (s, .ok res) else (s, .error e)
    | (s, .ok n) => match env.repr n s with
      | (s, .error e) => (s, .error e)
      | (s, .ok r) => (s, .ok (res ++ " name=" ++ r))
  match r1 with
  | (s, .error e) => (s, .error e)
  | (s, .ok res) =>
  -- :2173-2178 the instance attribute `mode`: absent is an `AttributeError`, skipped
  let r2 : S V σ × R String := match s.w.mode with
    | none => (s, .ok res)
    | some m => match env.repr m s with
      | (s, .error e) => (s, .error e)
      | (s, .ok r) => (s, .ok (res ++ " mode=" ++ r))
  match r2 with
  | (s, .error e) => (s, .error e)
  | (s, .ok res) =>
  -- :2179 `self.encoding` is `self._encoding`
  match env.repr s.w.encoding s with
  | (s, .error e) => (s, .error e)
  | (s, .ok r) => (s, .ok (res ++ " encoding=" ++ r ++ ">"))

/-- `_get_encoder()` (:2304-2307). -/
def getEncoder (env : Env V σ) (s : S V σ) : S V σ × R V :=
  match env.getIncEnc s.w.encoding s with
  | (s, .error e) => (s, .error e)
  | (s, .ok mk) =>
    -- `self._encoder = make_encoder(self._errors); return self._encoder`
    match env.call mk [s.w.errors] s with
    | (s, .error e) => (s, .error e)
    | (s, .ok enc) => ({ s with w := { s.w with encoder := enc } }, .ok enc)

/-- `_get_locale_encoding()` (:2335-2342). -/
def getLocaleEncoding (env : Env V σ) (s : S V σ) : S V σ × R V :=
  match env.importLocale s with
  | (s, .error e) => if e.isa "ImportError" then (s, .ok (env.ofStr "utf-8")) else (s, .error e)
  | (s, .ok m) => callMethod env m "getencoding" [] s

end TW

/-! ## `StringIO.__repr__` -/

namespace SIO

/-- What the class's `__module__` is (type_module, Objects/typeobject.c:1643-1667, for a
heap type: the `__module__` entry of the class dict): absent, a `str`, or another
object. -/
inductive ModAttr where
  | missing
  | str (s : String)
  | other
  deriving Repr, DecidableEq, Inhabited

/-- `%p` of `PyUnicode_FromFormat` on Linux: glibc's `0x` and lowercase hex digits. -/
def ptr (addr : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 addr)

/-- `object_repr`, Objects/typeobject.c:7538-7563, for an object at `addr` whose class
has the given `__module__`, `__qualname__` and `__name__` (its `tp_name`): an absent
`__module__` is cleared (:7545-7546) and a non-`str` dropped (:7547-7549); with a `str`
module other than `'builtins'`, `<module.qualname object at %p>`, else
`<tp_name object at %p>`. -/
def objectRepr (mod : ModAttr) (qualname name : String) (addr : Nat) : String :=
  match mod with
  | .str m =>
    if m = "builtins" then "<" ++ name ++ " object at " ++ ptr addr ++ ">"
    else "<" ++ m ++ "." ++ qualname ++ " object at " ++ ptr addr ++ ">"
  | _ => "<" ++ name ++ " object at " ++ ptr addr ++ ">"

/-- `StringIO.__repr__()` (:2773-2776): `object.__repr__(self)`, not
`TextIOWrapper.__repr__`: nothing of the object is read but its class and address. -/
def repr (mod : ModAttr) (qualname name : String) (addr : Nat) : String :=
  objectRepr mod qualname name addr

end SIO

end PyLean.PyIO.Dlg
