import PyLean.ImportSys.Base
import PyLean.UnicodeObj.FormatStr

/-!
Objects, exceptions, state and effect monad shared by the models of `Lib/runpy.py`,
`Lib/pkgutil.py` and `Lib/py_compile.py` (CPython 3.15.2).

Scope, stated once for the three files:
* One thread. Objects are compared by identity (`Obj.ref`, `Obj.mod`, `Obj.dict` carry their
  identity), `str` and `int` by value; a class overriding `__eq__` or `__hash__` of a value that
  lands in `sys.path`, `__path__` or a dict key is out of scope.
* `sys.modules`, `sys.argv`, `sys.path`, `sys.path_hooks`, `sys.meta_path` and
  `sys.path_importer_cache` are the objects those names hold now: callbacks may mutate them; they
  are not rebound to non-lists. `sys.modules` and `sys.path_importer_cache` have `str` keys.
* Every other effect is a callback over the rest of the interpreter state `St.u` (of any type):
  attribute lookups, calls, imports, `find_spec`, `exec`, the file system, `warnings.warn`. Each
  may raise and may change the whole state, including the fields above.
* An exception records its class's MRO (names, most derived first), `str()` of it,
  `ImportError.name` (a `str` or `None`), and the class of `__cause__` when `raise ... from` set
  one. `__context__` and tracebacks are not recorded.
-/

namespace PyLean.ImportSys.Run

open PyLean.UnicodeObj

/-- A Python object: `None`, a `str`, an `int`, an opaque object with identity `n` (a spec,
loader, code object, importer, the `object()` sentinel, a list, ...), a module whose `__dict__`
is dict `d` of the heap, or dict `d` itself. -/
inductive Obj where
  | none
  | str (s : String)
  | int (n : Int)
  | bool (b : Bool)
  | ref (n : Nat)
  | mod (d : Nat)
  | dict (d : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `type(o).__name__` for the objects whose type is fixed. -/
def Obj.tpName : Obj → String
  | .none => "NoneType" | .str _ => "str" | .int _ => "int" | .bool _ => "bool" | .ref _ => "object"
  | .mod _ => "module" | .dict _ => "dict"

/-- `repr(s)` of a `str` (`unicode_repr`, `UnicodeObj/Repr.lean`). -/
def pyRepr (s : String) : String := toLeanString (unicodeRepr (lit s))

/-- `repr(o)`; an opaque object's repr is not modelled (`~`). -/
def Obj.repr : Obj → String
  | .none => "None" | .str s => pyRepr s | .int n => toString n
  | .bool b => if b then "True" else "False"
  | _ => "~<object>"

/-- `str(o)`, as `%s` inserts it. -/
def Obj.toStr : Obj → String
  | .str s => s
  | o => o.repr

/-- An exception: the MRO of its class (most derived first), `str()` of it, `ImportError.name`
and the class of `__cause__`. -/
structure PExc where
  mro : List String
  msg : String
  name : Option String := none
  cause : Option String := none
  deriving Repr, DecidableEq, Inhabited

def PExc.cls (e : PExc) : String := e.mro.headD ""

instance decEqExcept {α : Type} [DecidableEq α] : DecidableEq (Except PExc α)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b =>
    if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

/-- `isinstance(e, C)`. -/
def PExc.isA (e : PExc) (c : String) : Bool := e.mro.contains c

/-- The MRO names of the builtin classes this code raises or catches. -/
def mroOf : String → List String
  | "ModuleNotFoundError" => ["ModuleNotFoundError", "ImportError", "Exception", "BaseException"]
  | "KeyError" => ["KeyError", "LookupError", "Exception", "BaseException"]
  | "IndexError" => ["IndexError", "LookupError", "Exception", "BaseException"]
  | "FileExistsError" => ["FileExistsError", "OSError", "Exception", "BaseException"]
  | "FileNotFoundError" => ["FileNotFoundError", "OSError", "Exception", "BaseException"]
  | "PermissionError" => ["PermissionError", "OSError", "Exception", "BaseException"]
  | "NotADirectoryError" => ["NotADirectoryError", "OSError", "Exception", "BaseException"]
  | "IsADirectoryError" => ["IsADirectoryError", "OSError", "Exception", "BaseException"]
  | "SystemExit" => ["SystemExit", "BaseException"]
  | "KeyboardInterrupt" => ["KeyboardInterrupt", "BaseException"]
  | c => [c, "Exception", "BaseException"]

def mkE (cls msg : String) : PExc := { mro := mroOf cls, msg }

/-- Not a Python exception: model fuel ran out. -/
def fuelE : PExc := { mro := ["<model fuel exhausted>"], msg := "" }

/-- The interpreter state: the `sys` containers the code touches directly, the heap of dicts
(module and globals namespaces), a counter for fresh objects, the text written to `sys.stderr`
by the code itself, and the rest (`u`). -/
structure St (U : Type) where
  modules : List (String × Obj) := []
  argv : List Obj := []
  path : List Obj := []
  hooks : List Obj := []
  metaPath : List Obj := []
  pic : List (String × Obj) := []
  dicts : List (List (String × Obj)) := []
  fresh : Nat := 0
  stderr : String := ""
  u : U

/-- Code that runs on the state and returns a value or raises; changes made before an exception
stay. -/
def RM (U α : Type) : Type := St U → St U × Except PExc α

variable {U α β : Type}

instance : Monad (RM U) where
  pure a := fun s => (s, .ok a)
  bind x f := fun s =>
    match x s with
    | (s1, .ok a) => f a s1
    | (s1, .error e) => (s1, .error e)

@[simp] theorem pure_run (a : α) (s : St U) : (pure a : RM U α) s = (s, .ok a) := rfl

@[simp] theorem bind_run (x : RM U α) (f : α → RM U β) (s : St U) :
    (x >>= f) s = (match x s with
      | (s1, .ok a) => f a s1
      | (s1, .error e) => (s1, .error e)) := rfl

def raise (e : PExc) : RM U α := fun s => (s, .error e)
def getS : RM U (St U) := fun s => (s, .ok s)
def modS (f : St U → St U) : RM U Unit := fun s => (f s, .ok ())

@[simp] theorem raise_run (e : PExc) (s : St U) : (raise e : RM U α) s = (s, .error e) := rfl
@[simp] theorem getS_run (s : St U) : (getS : RM U (St U)) s = (s, .ok s) := rfl
@[simp] theorem modS_run (f : St U → St U) (s : St U) : (modS f : RM U Unit) s = (f s, .ok ()) :=
  rfl

/-- `try: x except: h(e)`. -/
def tryE (x : RM U α) (h : PExc → RM U α) : RM U α := fun s =>
  match x s with
  | (s1, .error e) => h e s1
  | r => r

/-- `try: x finally: fin`: an exception of `fin` replaces the outcome of `x`. This is also the
`with` statement over a context manager whose `__exit__` returns `None`. -/
def finallyE (x : RM U α) (fin : RM U Unit) : RM U α := fun s =>
  match x s with
  | (s1, r) =>
    match fin s1 with
    | (s2, .ok ()) => (s2, r)
    | (s2, .error e) => (s2, .error e)

@[simp] theorem tryE_run (x : RM U α) (h : PExc → RM U α) (s : St U) :
    tryE x h s = (match x s with
      | (s1, .error e) => h e s1
      | r => r) := rfl

@[simp] theorem finallyE_run (x : RM U α) (fin : RM U Unit) (s : St U) :
    finallyE x fin s = (match fin (x s).1 with
      | (s2, .ok ()) => (s2, (x s).2)
      | (s2, .error e) => (s2, .error e)) := by
  simp only [finallyE]

/-! ### Dicts as association lists (insertion order) -/

/-- `d[k]` / `k in d`: the value of key `k`. -/
def lk {β : Type} (k : String) : List (String × β) → Option β
  | [] => none
  | (k', v) :: r => if k' = k then some v else lk k r

/-- `d[k] = v`: an existing key keeps its place, a new key goes last. -/
def setK {β : Type} (k : String) (v : β) : List (String × β) → List (String × β)
  | [] => [(k, v)]
  | (k', w) :: r => if k' = k then (k', v) :: r else (k', w) :: setK k v r

/-- `del d[k]`. -/
def delK {β : Type} (k : String) (l : List (String × β)) : List (String × β) :=
  l.filter (fun p => p.1 != k)

/-- `d.update(items)`, items in order. -/
def updK {β : Type} (d : List (String × β)) : List (String × β) → List (String × β)
  | [] => d
  | (k, v) :: r => updK (setK k v d) r

/-- `KeyError(k)` for a `str` key: `str()` of it is `repr(k)`. -/
def keyErr (k : String) : PExc := mkE "KeyError" (pyRepr k)

/-! ### `sys.modules` -/

def modGet (k : String) : RM U (Option Obj) := fun s => (s, .ok (lk k s.modules))

/-- `sys.modules[k]`. -/
def modItem (k : String) : RM U Obj := fun s =>
  match lk k s.modules with
  | some v => (s, .ok v)
  | none => (s, .error (keyErr k))

def modSet (k : String) (v : Obj) : RM U Unit := modS fun s => { s with modules := setK k v s.modules }

/-- `del sys.modules[k]`. -/
def modDel (k : String) : RM U Unit := fun s =>
  match lk k s.modules with
  | some _ => ({ s with modules := delK k s.modules }, .ok ())
  | none => (s, .error (keyErr k))

/-! ### The heap of dicts -/

def dictGet (d : Nat) (s : St U) : List (String × Obj) := s.dicts.getD d []

def dictSet (d : Nat) (items : List (String × Obj)) (s : St U) : St U :=
  { s with dicts := s.dicts.set d items }

/-- `run_globals.update(items)` for dict `d`. -/
def dictUpdate (d : Nat) (items : List (String × Obj)) : RM U Unit :=
  modS fun s => dictSet d (updK (dictGet d s) items) s

/-- A new dict with these items: its id is the next index of the heap. -/
def newDict (items : List (String × Obj)) : RM U Nat := fun s =>
  ({ s with dicts := s.dicts ++ [items] }, .ok s.dicts.length)

/-- `d.copy()`: a new dict with the items of `d` now. -/
def dictCopy (d : Nat) : RM U Nat := fun s => newDict (dictGet d s) s

/-- `object()`: a fresh object, not equal to any object that exists. -/
def freshObj : RM U Obj := fun s => ({ s with fresh := s.fresh + 1 }, .ok (.ref s.fresh))

/-- `ModuleType(name)`, `Objects/moduleobject.c` (`module___init___impl`, `module_init_dict`):
a non-`str` name is a `TypeError` of the argument clinic; the new module's dict holds
`__name__`, `__doc__`, `__package__`, `__loader__`, `__spec__` in that order. -/
def moduleType (name : Obj) : RM U Obj :=
  match name with
  | .str n => do
    let d ← newDict [("__name__", .str n), ("__doc__", .none), ("__package__", .none),
      ("__loader__", .none), ("__spec__", .none)]
    pure (.mod d)
  | o => raise (mkE "TypeError" s!"module.__init__() argument 'name' must be str, not {o.tpName}")

/-! ### `sys.argv` and `sys.path` -/

/-- `sys.argv[0]`. -/
def argv0 : RM U Obj := fun s =>
  match s.argv with
  | v :: _ => (s, .ok v)
  | [] => (s, .error (mkE "IndexError" "list index out of range"))

/-- `sys.argv[0] = v`. -/
def setArgv0 (v : Obj) : RM U Unit := fun s =>
  match s.argv with
  | _ :: r => ({ s with argv := v :: r }, .ok ())
  | [] => (s, .error (mkE "IndexError" "list assignment index out of range"))

/-- `sys.path[0]`. -/
def path0 : RM U Obj := fun s =>
  match s.path with
  | v :: _ => (s, .ok v)
  | [] => (s, .error (mkE "IndexError" "list index out of range"))

/-- `list.remove(x)`: the first item `== x`. -/
def removeFirst (x : Obj) : List Obj → Option (List Obj)
  | [] => none
  | y :: r => if y = x then some r else (removeFirst x r).map (y :: ·)

/-- `sys.path.remove(x)`: `ValueError` when absent. -/
def pathRemove (x : Obj) : RM U Unit := fun s =>
  match removeFirst x s.path with
  | some p => ({ s with path := p }, .ok ())
  | none => (s, .error (mkE "ValueError" "list.remove(x): x not in list"))

def writeErr (t : String) : RM U Unit := modS fun s => { s with stderr := s.stderr ++ t }

/-! ### Strings -/

def startsWith (s p : String) : Bool := p.toList.isPrefixOf s.toList
def endsWith (s p : String) : Bool := p.toList.reverse.isPrefixOf s.toList.reverse
def containsC (s : String) (c : Char) : Bool := s.toList.contains c

/-- `s[:-k]` for `k <= len(s)`. -/
def dropRight (s : String) (k : Nat) : String := String.ofList (s.toList.take (s.length - k))

/-! ### Callbacks -/

/-- What `pkgutil.iter_importer_modules`'s `singledispatch` sees of an importer: an instance of
`importlib.machinery.FileFinder` (or a subclass), of `zipimport.zipimporter`, or anything else. -/
inductive IKind where
  | fileFinder
  | zip
  | other
  deriving Repr, DecidableEq

/-- The `optimization` argument `py_compile.compile` passes to `cache_from_source`: absent, an
`int`, or `''`. -/
inductive OptArg where
  | absent
  | int (n : Int)
  | empty
  deriving Repr, DecidableEq

/-- Every lookup and call the three files make into code outside them. Each runs on the whole
state and may raise. -/
structure Ops (U : Type) where
  /-- `getattr(o, name)`. -/
  getAttr : Obj → String → RM U Obj
  /-- `f(*args)`. -/
  call : Obj → List Obj → RM U Obj
  /-- `bool(o)`. -/
  truthy : Obj → RM U Bool
  /-- `for x in o`: the value the `n`-th `next()` gives (`none`: `StopIteration`). Called for
  `n = 0, 1, ...` in order, once each. -/
  item : Obj → Nat → RM U (Option Obj)
  /-- `a, b = o`. -/
  unpack2 : Obj → RM U (Obj × Obj)
  /-- `__import__(name)` (the module returned is discarded). -/
  import_ : String → RM U Unit
  /-- `importlib.import_module(name)`. -/
  importModule : String → RM U Obj
  /-- `importlib.util.find_spec(name)`. -/
  findSpec : String → RM U Obj
  /-- `warnings.warn(RuntimeWarning(msg))`. -/
  warn : String → RM U Unit
  /-- `exec(code, globals)` with dict `globals` of the heap. -/
  exec : Obj → Nat → RM U Unit
  /-- `o.__dict__` for an object that is not a `.mod`: a dict of the heap. -/
  dictOf : Obj → RM U Nat
  /-- `sys.executable`. -/
  executable : String
  /-- `os.fsdecode(o)`. -/
  fsdecode : Obj → RM U String
  /-- `os.path.abspath(p)`. -/
  abspath : String → RM U String
  /-- `io.open_code(p)`: an open binary file. -/
  openCode : String → RM U Obj
  /-- `f.read(n)` (`none`: `f.read()`). -/
  read : Obj → Option Nat → RM U (List Nat)
  /-- `f.close()`, as the `with` statement calls it. -/
  close : Obj → RM U Unit
  /-- `marshal.load(f)`. -/
  marshalLoad : Obj → RM U Obj
  /-- `compile(source, filename, 'exec', module=module)`. -/
  compile : List Nat → String → String → RM U Obj
  /-- The importer's type, for `singledispatch`. -/
  kindOf : Obj → IKind
  /-- `zipimport._zip_directory_cache[archive]`: its keys in order (`KeyError` when absent). -/
  zipKeys : String → RM U (List String)
  /-- `importlib.machinery.all_suffixes()`. -/
  suffixes : List String
  /-- `os.path.isdir(p)`, `os.path.isfile(p)`, `os.path.islink(p)`, `os.path.exists(p)`. -/
  isdir : String → RM U Bool
  isfile : String → RM U Bool
  islink : String → RM U Bool
  pexists : String → RM U Bool
  /-- `os.listdir(p)`. -/
  listdir : String → RM U (List String)
  /-- `importlib._bootstrap._load(spec)`. -/
  bootLoad : Obj → RM U Obj
  /-- `open(p)` (text mode). -/
  openText : String → RM U Obj
  /-- `os.environ.get(k)`. -/
  getenv : String → RM U (Option String)
  /-- `importlib.util.cache_from_source(file)` / `(file, optimization=o)`. -/
  cacheFromSource : String → OptArg → RM U String
  /-- `os.makedirs(d)`. -/
  makedirs : String → RM U Unit
  /-- `SourceFileLoader('<py_compile>', file).get_data(file)`. -/
  getData : String → RM U (List Nat)
  /-- `loader.source_to_code(data, path, _optimize=optimize)`. -/
  sourceToCode : List Nat → String → Int → RM U Obj
  /-- `traceback.format_exception_only(exc_type, exc_value)`, joined. -/
  formatExcOnly : PExc → RM U String
  /-- `loader.path_stats(file)`: `int()` of `'mtime'` and `'size'`. -/
  pathStats : String → RM U (Int × Int)
  /-- `importlib.util.source_hash(data)`. -/
  sourceHash : List Nat → RM U (List Nat)
  /-- `marshal.dumps(code)`. -/
  dumps : Obj → RM U (List Nat)
  /-- `_bootstrap_external._calc_mode(path)`. -/
  calcMode : String → RM U Nat
  /-- `_bootstrap_external._write_atomic(path, data, mode)`. -/
  writeAtomic : String → List Nat → Nat → RM U Unit
  /-- `parser.parse_args()` of `py_compile.main`: `quiet` and `filenames`. -/
  parseArgs : RM U (Bool × List String)
  /-- `sys.stdin.readlines()`. -/
  stdinLines : RM U (List String)
  /-- `sys.implementation.cache_tag`. -/
  cacheTag : RM U Obj

/-- `o.name(*args)`: the attribute lookup, then the call. -/
def callM (O : Ops U) (o : Obj) (n : String) (args : List Obj) : RM U Obj := do
  let f ← O.getAttr o n
  O.call f args

/-- `hasattr(o, name)`: `getattr`, an `AttributeError` is `False`, other exceptions propagate. -/
def hasattrM (O : Ops U) (o : Obj) (n : String) : RM U Bool :=
  tryE (do let _ ← O.getAttr o n; pure true)
    (fun e => if e.isA "AttributeError" then pure false else raise e)

/-- `getattr(o, name, dflt)`. -/
def getattrD (O : Ops U) (o : Obj) (n : String) (dflt : Obj) : RM U Obj :=
  tryE (O.getAttr o n) (fun e => if e.isA "AttributeError" then pure dflt else raise e)

/-- `bool(o)`: fixed for `None`, `bool`, `str` and `int`, `Ops.truthy` for other objects. -/
def truthyM (O : Ops U) : Obj → RM U Bool
  | .none => pure false
  | .bool b => pure b
  | .str s => pure !s.isEmpty
  | .int n => pure (n != 0)
  | o => O.truthy o

/-- `o.__dict__`: dict `d` for a module made here, `Ops.dictOf` otherwise. -/
def dictOfM (O : Ops U) : Obj → RM U Nat
  | .mod d => pure d
  | o => O.dictOf o

end PyLean.ImportSys.Run
