import PyLean.Core

/-!
State, values and the effect monad of the import-system model (`Lib/importlib/_bootstrap.py`
and `Python/import.c`, CPython 3.15.2).

Scope, stated once for the whole module:
* One thread. `_ModuleLock.acquire` never raises `_DeadlockError` (a lock held by this thread is
  re-entered, `Lib/importlib/_bootstrap.py:304-370`), so `_lock_unlock_module`, the module-lock
  context managers and `_ImportLockContext` have no observable effect.
* No audit hooks (`sys.audit`), no `-X importtime`, no `-v`. Lazy imports: `sys.lazy_modules`
  is modelled (`Heap.lazy`, the names `_imp._set_lazy_attributes` discards,
  `Python/import.c:290-296`), but no lazy submodule is pending (`LAZY_PENDING_SUBMODULES` is empty,
  so `_PyImport_ClearLazySubmodule` returns at `Python/import.c:4307-4310` and C's
  `has_lazy_submodules` check of `:4060-4064` is off): no `lazy import` statement has run.
* Warnings are recorded, never turned into errors (the "always" filter).
* `sys.modules` is one dict that is never rebound; its values are module objects or `None`.
  A module's `__spec__` is absent, `None`, or a `ModuleSpec` whose `_initializing` is a bool;
  its `__path__` and `__all__` are plain attributes. `sys.meta_path` is fixed for one import.
* Finders, `create_module` and `exec_module` are arbitrary callbacks (`Env`): they may raise,
  read and change `sys.modules`, and create modules and specs.
-/

namespace PyLean.ImportSys

/-- A raised exception: class name, `str()` of it, and `ImportError.name` and `.path` for
`ImportError` and `ModuleNotFoundError` (none otherwise). A message starting with `~` is text the model does not
render exactly. -/
structure Exc where
  cls : String
  msg : String
  name : Option String := none
  /-- `ImportError.path` (none otherwise). -/
  path : Option String := none
  deriving Repr, DecidableEq, Inhabited

def Exc.importError (msg : String) (name : Option String := none) : Exc :=
  { cls := "ImportError", msg, name }
def Exc.notFound (msg : String) (name : String) : Exc :=
  { cls := "ModuleNotFoundError", msg, name := some name }
def Exc.typeError (msg : String) : Exc := { cls := "TypeError", msg }
def Exc.valueError (msg : String) : Exc := { cls := "ValueError", msg }
def Exc.attrError (msg : String) : Exc := { cls := "AttributeError", msg }
def Exc.keyError (msg : String) : Exc := { cls := "KeyError", msg }
/-- Not a Python exception: model fuel ran out. -/
def Exc.fuel : Exc := { cls := "<model fuel exhausted>", msg := "" }
/-- Not a Python exception: a branch the source makes unreachable. -/
def Exc.unreachable : Exc := { cls := "<unreachable>", msg := "" }

/-- A Python object as the import front end sees it in a globals dict, a fromlist or a module's
`__name__`: a `str`, an `int` (any object without the attributes asked for), `None`, or a
`types.SimpleNamespace` with a `parent` attribute (`ns`) or without one (`ns0`), a stand-in
`__spec__`. -/
inductive Val where
  | none
  | str (s : String)
  | int (n : Int)
  | ns (parent : Val)
  | ns0
  deriving Repr, DecidableEq, Inhabited

/-- `tp_name`, as `'%.100s' object has no attribute` prints it. -/
def Val.tpName : Val → String
  | .none => "NoneType" | .str _ => "str" | .int _ => "int" | .ns _ | .ns0 => "types.SimpleNamespace"

/-- `type(v).__name__`. -/
def Val.typeName : Val → String
  | .none => "NoneType" | .str _ => "str" | .int _ => "int" | .ns _ | .ns0 => "SimpleNamespace"

/-- `str(type(v))`. -/
def Val.typeRepr (v : Val) : String := s!"<class '{v.tpName}'>"

/-- One character of `unicode_repr`, `Objects/unicodeobject.c`, for printable ASCII and the
escapes `\\`, quote, `\n`, `\r`, `\t`, `\xNN` below 0x20 and 0x7f. -/
def reprChar (quote c : Char) : String :=
  if c == quote || c == '\\' then s!"\\{c}"
  else if c == '\n' then "\\n"
  else if c == '\r' then "\\r"
  else if c == '\t' then "\\t"
  else if c.toNat < 32 || c.toNat == 127 then
    let h := Nat.toDigits 16 c.toNat
    let h := if h.length < 2 then '0' :: h else h
    "\\x" ++ String.ofList h
  else c.toString

/-- `repr(s)` of a `str`: single quotes unless the text has `'` and no `"`. -/
def reprStr (s : String) : String :=
  let quote := if s.contains '\'' && !s.contains '"' then '"' else '\''
  quote.toString ++ String.join (s.toList.map (reprChar quote)) ++ quote.toString

/-- `repr(v)`. -/
def Val.repr : Val → String
  | .none => "None"
  | .str s => reprStr s
  | .int n => toString n
  | .ns0 => "namespace()"
  | .ns p => "namespace(parent=" ++ p.repr ++ ")"

/-- `format(v, '')`, as an f-string inserts it. -/
def Val.fmt : Val → String
  | .str s => s
  | v => v.repr

/-- `a == b` for the values above: strs and ints by value, and two `SimpleNamespace`s when their
attribute dicts are equal (`namespace_richcompare`, `Objects/namespaceobject.c`). -/
def Val.pyEq : Val → Val → Bool
  | .str a, .str b => a == b
  | .int a, .int b => a == b
  | .none, .none => true
  | .ns a, .ns b => a.pyEq b
  | .ns0, .ns0 => true
  | _, _ => false

/-- Python truth value. -/
def Val.truthy : Val → Bool
  | .none => false
  | .str s => !s.isEmpty
  | .int n => n != 0
  | .ns _ | .ns0 => true

/-! ### Strings -/

/-- Index of the first `c` in `s`. -/
def findChar (c : Char) : List Char → Option Nat
  | [] => none
  | x :: xs => if x = c then some 0 else (findChar c xs).map (· + 1)

/-- Index of the last `c` in `s`. -/
def rfindChar (c : Char) : List Char → Option Nat
  | [] => none
  | x :: xs =>
    match rfindChar c xs with
    | some i => some (i + 1)
    | none => if x = c then some 0 else none

/-- `s.partition('.')[0]`. -/
def partition0 (s : String) : String :=
  match findChar '.' s.toList with
  | some i => String.ofList (s.toList.take i)
  | none => s

/-- `s.rpartition('.')[0]`. -/
def rpartition0 (s : String) : String :=
  match rfindChar '.' s.toList with
  | some i => String.ofList (s.toList.take i)
  | none => ""

/-- `s.rpartition('.')[2]`. -/
def rpartition2 (s : String) : String :=
  match rfindChar '.' s.toList with
  | some i => String.ofList (s.toList.drop (i + 1))
  | none => s

/-- `str.rsplit(c, k)` for a one-character separator (`rsplit_char`,
`Objects/stringlib/split.h`): scanning from the right, split at the last `c`, then rsplit the part
before it with `k - 1` splits left; `k = 0` or no `c` leaves `[s]`. -/
def rsplitChar (c : Char) (s : List Char) : Nat → List (List Char)
  | 0 => [s]
  | k + 1 =>
    match rfindChar c s with
    | some i => rsplitChar c (s.take i) k ++ [s.drop (i + 1)]
    | none => [s]

/-! ### Heap -/

/-- What a module's `__spec__` attribute holds. -/
inductive SpecAttr where
  | absent
  | none
  | spec (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `spec.loader`: `None`, a `NamespaceLoader` that `_init_module_attrs` put there, or a user
loader (an index into `Env`). -/
inductive LoaderRef where
  | none
  | ns
  | user (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A `ModuleSpec`. `isPkg` is `submodule_search_locations is not None`; `origin` is `None` or a
str; `hasLocation` is `_set_fileattr`. -/
structure SpecObj where
  name : String
  isPkg : Bool
  loader : LoaderRef
  initializing : Bool := false
  uninit : List String := []
  origin : Option String := none
  hasLocation : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- `ModuleSpec.parent`, `_bootstrap.py:630-635`. -/
def SpecObj.parent (sp : SpecObj) : String :=
  if !sp.isPkg then rpartition0 sp.name else sp.name

/-- A module object (`types.ModuleType`). `attrs` are the other names in its `__dict__`; `bound`
holds the value of those the import system set to a module or `None` (`setattr(parent, child,
module)`), the other attributes' values are not needed. `loaderSet` is `__loader__ is not None`;
`package` is `__package__` (a fresh module has `None`); `file` is `__file__` (`none`: absent). -/
structure ModObj where
  name : Val
  path : Bool := false
  spec : SpecAttr := .none
  all : Option (List Val) := none
  attrs : List String := []
  loaderSet : Bool := false
  package : Val := .none
  file : Option Val := none
  bound : List (String × Option Nat) := []
  deriving Repr, DecidableEq, Inhabited

/-- `sys.modules` in insertion order (a value `none` is a `None` entry), and every module and
spec object, addressed by index. -/
structure Heap where
  modules : List (String × Option Nat)
  mods : List ModObj
  specs : List SpecObj
  /-- `sys.lazy_modules`, a set of names. -/
  lazy : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- `sys.modules.get(name, _NEEDS_LOADING)`: `none` for a missing key. -/
def Heap.get? (h : Heap) (name : String) : Option (Option Nat) := h.modules.lookup name

def Heap.contains (h : Heap) (name : String) : Bool := (h.get? name).isSome

/-- `sys.modules[name] = v`: an existing key keeps its place, a new key goes last. -/
def setEntry (name : String) (v : Option Nat) : List (String × Option Nat) → List (String × Option Nat)
  | [] => [(name, v)]
  | (k, w) :: rest => if k = name then (k, v) :: rest else (k, w) :: setEntry name v rest

/-- `del sys.modules[name]` (the dict has one entry per key). -/
def delEntry (name : String) (l : List (String × Option Nat)) : List (String × Option Nat) :=
  l.filter (·.1 != name)

def Heap.mod (h : Heap) (i : Nat) : ModObj := h.mods.getD i default
def Heap.spec (h : Heap) (i : Nat) : SpecObj := h.specs.getD i default

/-- `hasattr(module, x)` for a module object: the names of its `__dict__`. Attributes of
`types.ModuleType` itself (`__class__`, `__dict__`, ...) are out of scope; a fresh module's dict
holds `__name__`, `__doc__`, `__package__`, `__loader__` and `__spec__`. -/
def ModObj.has (m : ModObj) (x : String) : Bool :=
  x == "__name__" || x == "__doc__" || x == "__package__" || x == "__loader__"
  || (x == "__spec__" && m.spec != .absent) || (x == "__path__" && m.path)
  || (x == "__all__" && m.all.isSome) || (x == "__file__" && m.file.isSome) || m.attrs.contains x

/-- A warning: category and message. -/
abbrev Warn := String × String

/-- Outcome of running import code: the heap after it (also after an exception, which does not
undo changes), the warnings it emitted, and its value or exception. -/
structure Res (α : Type) where
  heap : Heap
  warns : List Warn
  val : Except Exc α

/-- Import code: a heap transformer that may raise and emits warnings. Code cannot read the
warnings emitted so far. -/
def M (α : Type) : Type := Heap → Res α

instance : Monad M where
  pure a h := ⟨h, [], .ok a⟩
  bind x f h :=
    match x h with
    | ⟨h1, w1, .ok a⟩ => let r := f a h1; ⟨r.heap, w1 ++ r.warns, r.val⟩
    | ⟨h1, w1, .error e⟩ => ⟨h1, w1, .error e⟩

def raise {α : Type} (e : Exc) : M α := fun h => ⟨h, [], .error e⟩
def getH : M Heap := fun h => ⟨h, [], .ok h⟩
def modifyH (f : Heap → Heap) : M Unit := fun h => ⟨f h, [], .ok ()⟩
def warn (cat msg : String) : M Unit := fun h => ⟨h, [(cat, msg)], .ok ()⟩

/-- `try: x except BaseException as e: k(e)`. -/
def catchM {α : Type} (x : M α) (k : Exc → M α) : M α := fun h =>
  match x h with
  | ⟨h1, w1, .ok a⟩ => ⟨h1, w1, .ok a⟩
  | ⟨h1, w1, .error e⟩ => let r := k e h1; ⟨r.heap, w1 ++ r.warns, r.val⟩

/-- `try: x finally: fin`: an exception of `fin` replaces the outcome of `x`. -/
def finallyM {α : Type} (x : M α) (fin : M Unit) : M α := fun h =>
  let r := x h
  let f := fin r.heap
  match f.val with
  | .ok _ => ⟨f.heap, r.warns ++ f.warns, r.val⟩
  | .error e => ⟨f.heap, r.warns ++ f.warns, .error e⟩

/-- `sys.modules[name]` (`KeyError` when missing). -/
def sysModulesItem (name : String) : M (Option Nat) := do
  match (← getH).get? name with
  | some v => pure v
  | none => raise (.keyError (reprStr name))

/-- `type(sys)(name)`: a fresh module, `_new_module`, `Lib/importlib/_bootstrap.py:48-49`. -/
def newModule (name : Val) : M Nat := fun h =>
  ⟨{ h with mods := h.mods ++ [{ name }] }, [], .ok h.mods.length⟩

def updMod (i : Nat) (f : ModObj → ModObj) : M Unit :=
  modifyH fun h => { h with mods := h.mods.modify i f }

def updSpec (i : Nat) (f : SpecObj → SpecObj) : M Unit :=
  modifyH fun h => { h with specs := h.specs.modify i f }

/-- The callbacks: `sys.meta_path` and the finder and loader objects on it. Finder `f` has a
`find_spec` attribute iff `hasFindSpec f`; user loader `l` has `create_module` / `exec_module`
iff `hasCreate l` / `hasExec l`, and its class is `loaderType l`. -/
structure Env where
  metaPath : Option (List Nat)
  hasFindSpec : Nat → Bool
  /-- `finder.find_spec(name, path)`: `path` is the parent module whose `__path__` it is. -/
  findSpec : Nat → String → Option Nat → M (Option Nat)
  hasCreate : Nat → Bool
  hasExec : Nat → Bool
  loaderType : Nat → String
  /-- `loader.create_module(spec)`: a module or `None`. -/
  create : Nat → Nat → M (Option Nat)
  /-- `loader.exec_module(module)`. -/
  exec : Nat → Nat → M Unit

/-- `import_(name)`: the import callback the front end passes down (`_gcd_import` in importlib,
`builtins.__import__` from C). Its value is not used by the callers modelled here. -/
abbrev ImportFn := String → M (Option Nat)

/-- The `globals` argument of `__import__`: left out (C `NULL`), `None`, a dict, or another
object. -/
inductive Globals where
  | absent
  | none
  | dict (d : List (String × Val))
  | other (v : Val)
  deriving Repr, DecidableEq, Inhabited

end PyLean.ImportSys
