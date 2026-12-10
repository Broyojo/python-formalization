import PyLean.ImportSys.ResBase
import PyLean.ImportSys.CachePath

/-!
`importlib.resources` (CPython 3.15.2): values, exceptions and the dispatcher the models of
`Lib/importlib/resources/{_adapters,_common,_functional,abc,simple,readers}.py` run on.

Everything this code does is duck-typed: it reads attributes of, calls, tests the truth of,
iterates and formats objects it was given. The model therefore never fixes what those objects
do. A value is `V O`: `None`, a `bool`, an exact `str`, an opaque object `obj o` (any object the
caller supplies: modules, specs, loaders, readers, traversables, files, iterators), a tuple, or an
instance of one of the classes these files define (by its constructor arguments, which are its
instance attributes). Every operation on a value goes through a dispatcher `D` (`getattr`, call,
truth, `iter`, `next`, `format(v, '')`, `==`, `repr`), and every function outside these files
(`importlib.import_module`, `io.TextIOWrapper`, `warnings.warn`, `inspect.stack`, `pathlib`,
`zipfile`) is an `Ext` callback. All of them may raise and may change the state `S`.

Each modelled body takes an arbitrary `D`, so a property of a body holds whatever the objects it
touches do (including the classes defined here, whose methods `knot` dispatches to the modelled
bodies). Exceptions are `PE O`: the class's MRO (most derived first; `except C` tests membership)
and `args`.

Scope: one thread; instances of the classes defined here are exact (no subclass overriding their
methods); class attributes other than the methods and properties these files define (`__class__`,
`__dict__`, ...) are out of scope for `knot`'s `getattr`.
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

/-- A Python value. -/
inductive V (O : Type) where
  | none
  | bool (b : Bool)
  /-- An exact `str`. -/
  | str (s : UStr)
  /-- Any other object, opaque. -/
  | obj (o : O)
  /-- A tuple or list built by this code. -/
  | tup (xs : List (V O))
  /-- `CompatibilityFiles.OrphanPath(*parts)`, `_adapters.py:112-139`. -/
  | orphan (parts : List (V O))
  /-- `CompatibilityFiles.ChildPath(reader, name)`, `_adapters.py:81-110`. -/
  | child (reader name : V O)
  /-- `CompatibilityFiles.SpecPath(spec, reader)`, `_adapters.py:46-79`. -/
  | specPath (spec reader : V O)
  /-- `CompatibilityFiles(spec)`, `_adapters.py:40-160`. -/
  | compat (spec : V O)
  /-- `TraversableResourcesLoader(spec)`, `_adapters.py:20-29`. -/
  | trl (spec : V O)
  /-- The class `TraversableResourcesLoader` itself (called by `SpecLoaderAdapter`). -/
  | trlClass
  /-- `SpecLoaderAdapter`'s default `adapter`, `lambda spec: spec.loader` (`_adapters.py:12`). -/
  | dfltAdapter
  /-- `SpecLoaderAdapter(spec, adapter)` with `self.loader = adapter(spec)`. -/
  | sla (spec loader : V O)
  /-- A bound method `self.m` of one of the classes above. -/
  | bound (self : V O) (m : String)
  /-- `iter(())`. -/
  | emptyIt
  /-- The generator `(CompatibilityFiles.ChildPath(self._reader, path) for path in it)`. -/
  | childGen (reader it : V O)
  /-- A generator `(x.name for x in it)`. -/
  | nameGen (it : V O)
  /-- A builtin class, by name (`str`, `NoneType`, ...): `v.__class__` of the values above. -/
  | cls (name : String)
  /-- An exact `int`. -/
  | int (i : Int)
  /-- `readers.FileReader` with its `path` (`readers.py:21-34`). -/
  | fileReader (path : V O)
  /-- `readers.ZipReader` with its `prefix` and `archive` (`readers.py:37-60`). -/
  | zipReader (pfx archive : V O)
  /-- `readers.MultiplexedPath` with its `_paths` (`readers.py:63-133`). -/
  | mplex (paths : List (V O))
  /-- `readers.NamespaceReader` with its `path` (`readers.py:136-184`). -/
  | nsReader (path : V O)
  /-- `simple.ResourceContainer(reader)` (`simple.py:50-70`). -/
  | resCont (reader : V O)
  /-- `simple.ResourceHandle(parent, name)` (`simple.py:73-95`). -/
  | resHandle (parent name : V O)
  /-- `itertools.chain(files, dirs)` built by `ResourceContainer.iterdir` (`simple.py:64-67`):
  `files` is the generator `(ResourceHandle(self, name) for name in it)` over the iterator `it`,
  `dirs` is `map(ResourceContainer, dirs)` over the iterator `dirs`. -/
  | rcChain (self it dirs : V O)

/-- An exception: its class's MRO (most derived first) and its `args`. -/
structure PE (O : Type) where
  mro : List String
  args : List (V O)

def PE.cls {O : Type} (e : PE O) : String := e.mro.headD ""

/-- `isinstance(e, C)`. -/
def PE.isA {O : Type} (e : PE O) (c : String) : Bool := e.mro.contains c

/-- The MRO of the builtin and `importlib.resources` exception classes this code raises. -/
def mroOf : String → List String
  | "FileNotFoundError" => ["FileNotFoundError", "OSError", "Exception", "BaseException"]
  | "NotADirectoryError" => ["NotADirectoryError", "OSError", "Exception", "BaseException"]
  | "IsADirectoryError" => ["IsADirectoryError", "OSError", "Exception", "BaseException"]
  | "PermissionError" => ["PermissionError", "OSError", "Exception", "BaseException"]
  | "KeyError" => ["KeyError", "LookupError", "Exception", "BaseException"]
  | "IndexError" => ["IndexError", "LookupError", "Exception", "BaseException"]
  | "ModuleNotFoundError" => ["ModuleNotFoundError", "ImportError", "Exception", "BaseException"]
  | c => [c, "Exception", "BaseException"]

/-- `C(msg)` for a builtin class `C` and a message. -/
def mkE {O : Type} (c : String) (msg : String) : PE O := { mro := mroOf c, args := [.str (u msg)] }

/-- `C()` with no arguments. -/
def mkE0 {O : Type} (c : String) : PE O := { mro := mroOf c, args := [] }

/-- `C(*args)`. -/
def mkEA {O : Type} (c : String) (args : List (V O)) : PE O := { mro := mroOf c, args := args }

/-- Not a Python exception: the model's fuel ran out. -/
def fuelE {O : Type} : PE O := { mro := ["<model fuel exhausted>"], args := [] }

/-- Code of this module: state `S`, exceptions `PE O`. -/
abbrev R (S O β : Type) := RE S (PE O) β

/-- The operations on values. `call f args kwargs` calls `f`. `next it` is `none` when `it` is
exhausted (`StopIteration`). `fmt v` is `FORMAT_SIMPLE`, `format(v, '')`. `eq a b` is `a == b`
(its result is an object). -/
structure D (S O : Type) where
  getattr : V O → String → R S O (V O)
  call : V O → List (V O) → List (String × V O) → R S O (V O)
  truth : V O → R S O Bool
  iter : V O → R S O (V O)
  next : V O → R S O (Option (V O))
  fmt : V O → R S O UStr
  eq : V O → V O → R S O (V O)
  repr : V O → R S O UStr
  /-- `rest` of `e.split(C)` for an exception group `e` (`None` when every leaf exception is a
  `C`); `split` runs `derive` (user code) and may raise. -/
  split : PE O → List String → R S O (Option (PE O))

variable {S O β : Type}

/-- `obj.m(*args, **kwargs)`: the attribute lookup, then the call (the arguments are values
already computed). -/
def callm (d : D S O) (v : V O) (m : String) (args : List (V O))
    (kw : List (String × V O) := []) : R S O (V O) := do
  let f ← d.getattr v m
  d.call f args kw

/-- `if a == b:` -/
def eqTest (d : D S O) (a b : V O) : R S O Bool := do
  let r ← d.eq a b
  d.truth r

/-- `try: x except C: k` for the exception class `C` (and its subclasses). -/
def catchC (c : String) (x : R S O β) (k : PE O → R S O β) : R S O β :=
  RE.catchIf (fun e => e.isA c) x k

/-- `hasattr(v, a)`: `getattr`, `False` on `AttributeError`, other exceptions propagate. -/
def hasattrD (d : D S O) (v : V O) (a : String) : R S O Bool :=
  catchC "AttributeError" (do let _ ← d.getattr v a; pure true) (fun _ => pure false)

/-- `getattr(v, a, None)`. -/
def getattrDflt (d : D S O) (v : V O) (a : String) : R S O (V O) :=
  catchC "AttributeError" (d.getattr v a) (fun _ => pure .none)

/-- `with contextlib.suppress(C): x` where `x` ends in `return v` (`Lib/contextlib.py:521-534`):
`suppress.__exit__` returns true when the exception is a `C`; when it is a `BaseExceptionGroup`,
`match, rest = exc.split(C)` (may raise): `rest is None` suppresses, otherwise `raise rest`; any
other exception propagates. A suppressed exception falls off the `with`: `None`. -/
def suppressExit (d : D S O) (cs : List String) (e : PE O) : R S O (V O) :=
  if cs.any e.isA then pure .none
  else if e.isA "BaseExceptionGroup" then do
    match ← d.split e cs with
    | none => pure .none
    | some r => RE.raise r
  else RE.raise e

def suppressC (d : D S O) (cs : List String) (x : R S O (V O)) : R S O (V O) :=
  RE.catchIf (fun _ => true) x (suppressExit d cs)

/-- Positional-or-keyword parameter `p` with a default: its value (the first positional
argument, else the keyword, else the default) and the arguments left. -/
def bindParam (p : String) (dflt : V O) (args : List (V O)) (kw : List (String × V O)) :
    V O × List (V O) × List (String × V O) :=
  match args with
  | a :: rest => (a, rest, kw)
  | [] => ((kw.lookup p).getD dflt, [], kw.filter (·.1 != p))

/-- Which implementation of the `singledispatch` function `resolve` runs (`_common.py:41-53`):
the one registered for `str` (also `str` subclasses), for `NoneType`, or the default. -/
inductive Disp where
  | str | none | dflt
  /-- `as_file`'s registration for `pathlib.Path` (`_common.py:154-160`). -/
  | path
  deriving DecidableEq

/-- Functions outside `importlib.resources` that this code calls. -/
structure Ext (S O : Type) where
  /-- `importlib.import_module(name)`. -/
  importModule : V O → R S O (V O)
  /-- `io.TextIOWrapper(file, *args, **kwargs)`. -/
  textIO : V O → List (V O) → List (String × V O) → R S O (V O)
  /-- `warnings.warn(message, category, stacklevel)` (category name, message, stacklevel; the
  default stacklevel is 1). -/
  warn : String → String → Nat → R S O Unit
  /-- `inspect.stack()`: each frame's `FrameInfo` as `(filename, function, frame)`. -/
  stack : R S O (List (V O × V O × V O))
  /-- `obj[key]` on a frame's `f_globals`. -/
  getitem : V O → V O → R S O (V O)
  /-- `isinstance(o, str)` for an opaque object (a `str` subclass instance); no user code. -/
  isStr : O → Bool
  /-- `isinstance(o, pathlib.Path)` (the type `as_file` dispatches on); no user code. -/
  isPath : O → Bool
  /-- `singledispatch`'s `dispatch(cls)` (`Lib/functools.py:950-972`) over a registry (class
  name, implementation): the implementation registered for the nearest class in `cls`'s MRO
  (the MRO walk and the cache may raise). -/
  dispatch : V O → List (String × Disp) → R S O Disp
  /-- `pathlib.Path(x)` (`os.fspath` of `x` may run user code and raise). -/
  pathOf : V O → R S O (V O)
  /-- `zipfile.Path(root, at)` (opens the archive; may raise `OSError`s). -/
  zipPath : V O → V O → R S O (V O)
  /-- `str(x)`. -/
  strOf : V O → R S O UStr
  /-- A binary operator on two values: `"+"` is `a + b`, `"+="` is `a += b`. -/
  binop : String → V O → V O → R S O (V O)
  /-- `x in y` for a `y` other than an exact `str`. -/
  contains : V O → V O → R S O Bool
  /-- `isinstance(x, str)`'s `__class__` fallback (`Objects/abstract.c:2603-2622`): the class
  object read from `x.__class__` is a type other than `type(x)` and a subclass of `str`. -/
  clsSubStr : V O → V O → Bool
  /-- `tempfile.mkstemp(suffix=suffix)`: `(fd, raw_path)`; creates the file. -/
  mkstemp : V O → R S O (V O × V O)
  /-- `os.write(fd, data)`. -/
  osWrite : V O → V O → R S O Unit
  /-- `os.close(fd)`. -/
  osClose : V O → R S O Unit
  /-- The function object `os.remove`, `_tempfile`'s default `_os_remove` (`_common.py:108`). -/
  osRemove : V O
  /-- `tempfile.TemporaryDirectory()`: the object (creates the directory; may raise). -/
  tempDir : R S O (V O)

/-! ### `_adapters.py` -/

/-- `SpecLoaderAdapter.__init__(spec, adapter)`, `_adapters.py:12-14`: `self.spec = spec`,
`self.loader = adapter(spec)`. -/
def slaInit (d : D S O) (spec adapter : V O) : R S O (V O) := do
  let l ← d.call adapter [spec] []
  pure (.sla spec l)

/-- `SpecLoaderAdapter.__getattr__(name)`, `:16-17`: `getattr(self.spec, name)`. -/
def slaGetattr (d : D S O) (spec : V O) (name : String) : R S O (V O) := d.getattr spec name

/-- `_io_wrapper(file, mode='r', *args, **kwargs)`, `_adapters.py:32-37`. -/
def ioWrapper (d : D S O) (X : Ext S O) (file mode : V O) (args : List (V O))
    (kw : List (String × V O)) : R S O (V O) := do
  if ← eqTest d mode (.str (u "r")) then X.textIO file args kw
  else if ← eqTest d mode (.str (u "rb")) then pure file
  else
    let m ← d.fmt mode
    RE.raise (mkEA "ValueError" [.str (u "Invalid mode value '" ++ m ++ u "', only 'r' and 'rb' are supported")])

/-- A call `_io_wrapper(file, *args, **kwargs)` binding `mode` (`_adapters.py:32`): the second
positional argument, else the keyword `mode`, else the default `'r'`. -/
def ioWrapperCall (d : D S O) (X : Ext S O) (file : V O) (args : List (V O))
    (kw : List (String × V O)) : R S O (V O) :=
  let (mode, rest, kw1) := bindParam "mode" (.str (u "r")) args kw
  ioWrapper d X file mode rest kw1

/-- `SpecPath.iterdir()`, `:56-62`. -/
def specIterdir (d : D S O) (reader : V O) : R S O (V O) := do
  if !(← d.truth reader) then pure .emptyIt
  else
    let c ← callm d reader "contents" []
    let it ← d.iter c
    pure (.childGen reader it)

/-- `SpecPath.joinpath(other)`, `:69-72`. -/
def specJoinpath (d : D S O) (reader other : V O) : R S O (V O) := do
  if !(← d.truth reader) then pure (.orphan [other])
  else pure (.child reader other)

/-- `SpecPath.name`, `:74-76`: `self._spec.name`. -/
def specName (d : D S O) (spec : V O) : R S O (V O) := d.getattr spec "name"

/-- `SpecPath.open(mode='r', *args, **kwargs)`, `:78-79`. -/
def specOpen (d : D S O) (X : Ext S O) (reader mode : V O) (args : List (V O))
    (kw : List (String × V O)) : R S O (V O) := do
  let f ← callm d reader "open_resource" [.none]
  ioWrapper d X f mode args kw

/-- `ChildPath.is_file()`, `:94-95`: `self._reader.is_resource(self.name)`. -/
def childIsFile (d : D S O) (reader name : V O) : R S O (V O) :=
  callm d reader "is_resource" [name]

/-- `ChildPath.is_dir()`, `:97-98`: `not self.is_file()`. -/
def childIsDir (d : D S O) (reader name : V O) : R S O (V O) := do
  let r ← childIsFile d reader name
  let b ← d.truth r
  pure (.bool !b)

/-- `ChildPath.joinpath(other)`, `:100-101`: `OrphanPath(self.name, other)`. -/
def childJoinpath (name other : V O) : V O := .orphan [name, other]

/-- `ChildPath.open(mode='r', *args, **kwargs)`, `:107-110`. -/
def childOpen (d : D S O) (X : Ext S O) (reader name mode : V O) (args : List (V O))
    (kw : List (String × V O)) : R S O (V O) := do
  let f ← callm d reader "open_resource" [name]
  ioWrapper d X f mode args kw

/-- `OrphanPath.__init__(*path_parts)`, `:118-121`. -/
def orphanInit (parts : List (V O)) : R S O (V O) :=
  if parts.length < 1 then
    RE.raise (mkE "ValueError" "Need at least one path part to construct a path")
  else pure (.orphan parts)

/-- `OrphanPath.joinpath(other)`, `:131-132`: `OrphanPath(*self._path, other)`. -/
def orphanJoinpath (parts : List (V O)) (other : V O) : R S O (V O) :=
  orphanInit (parts ++ [other])

/-- `OrphanPath.name`, `:134-136`: `self._path[-1]`. -/
def orphanName (parts : List (V O)) : R S O (V O) :=
  match parts.getLast? with
  | some p => pure p
  | none => RE.raise (mkE "IndexError" "tuple index out of range")

/-- `CompatibilityFiles._reader`, `:144-147`: `self.spec.loader.get_resource_reader(
self.spec.name)` under `suppress(AttributeError)` (`suppressC`: also an exception group of
only `AttributeError`s); a suppressed exception gives `None`. -/
def compatReader (d : D S O) (spec : V O) : R S O (V O) :=
  suppressC d ["AttributeError"] (do
    let l ← d.getattr spec "loader"
    let f ← d.getattr l "get_resource_reader"
    let n ← d.getattr spec "name"
    d.call f [n] [])

/-- `CompatibilityFiles._native()`, `:149-154`. -/
def compatNative (d : D S O) (spec : V O) : R S O (V O) := do
  let reader ← compatReader d spec
  if ← hasattrD d reader "files" then pure reader else pure (.compat spec)

/-- `CompatibilityFiles.__getattr__(attr)`, `:156-157`. -/
def compatGetattr (d : D S O) (spec : V O) (attr : String) : R S O (V O) := do
  let r ← compatReader d spec
  d.getattr r attr

/-- `CompatibilityFiles.files()`, `:159-160`: `SpecPath(self.spec, self._reader)`. -/
def compatFiles (d : D S O) (spec : V O) : R S O (V O) := do
  let r ← compatReader d spec
  pure (.specPath spec r)

/-- `TraversableResourcesLoader.get_resource_reader(name)`, `:28-29`:
`CompatibilityFiles(self.spec)._native()` (`name` is not used). -/
def trlGetResourceReader (d : D S O) (spec : V O) (_name : V O) : R S O (V O) :=
  compatNative d spec

/-- `wrap_spec(package)`, `:163-168`:
`SpecLoaderAdapter(package.__spec__, TraversableResourcesLoader)`. -/
def wrapSpec (d : D S O) (package : V O) : R S O (V O) := do
  let sp ← d.getattr package "__spec__"
  slaInit d sp .trlClass

/-! ### `abc.py`: the default methods of `Traversable` and `TraversableResources` -/

/-- `with cm as x: return body(x)`: `__enter__`, the body, then `__exit__(None, None, None)` (its
exception replaces the result); when the body raises, `__exit__(type, exc, tb)` is called and a
true result suppresses the exception (the function then falls off the `with` and returns
`None`). `enter`/`exit` are `type(cm).__enter__`/`__exit__`. -/
structure CM (S O : Type) where
  enter : V O → R S O (V O)
  exit : V O → Option (PE O) → R S O (V O)

def withReturn (d : D S O) (C : CM S O) (cm : V O) (body : V O → R S O (V O)) :
    R S O (V O) := fun s =>
  match C.enter cm s with
  | (s1, .error e) => (s1, .error e)
  | (s1, .ok x) =>
    match body x s1 with
    | (s2, .ok r) =>
      match C.exit cm none s2 with
      | (s3, .ok _) => (s3, .ok r)
      | (s3, .error e) => (s3, .error e)
    | (s2, .error e) =>
      match C.exit cm (some e) s2 with
      | (s3, .error e') => (s3, .error e')
      | (s3, .ok sup) =>
        match d.truth sup s3 with
        | (s4, .error e') => (s4, .error e')
        | (s4, .ok true) => (s4, .ok .none)
        | (s4, .ok false) => (s4, .error e)

/-- `Traversable.read_bytes()`, `abc.py:86-91`: `with self.open('rb') as strm: return
strm.read()`. -/
def travReadBytes (d : D S O) (C : CM S O) (self : V O) : R S O (V O) := do
  let cm ← callm d self "open" [.str (u "rb")]
  withReturn d C cm (fun strm => callm d strm "read" [])

/-- `Traversable.read_text(encoding=None, errors=None)`, `abc.py:93-100`:
`with self.open(encoding=encoding, errors=errors) as strm: return strm.read()`. -/
def travReadText (d : D S O) (C : CM S O) (self encoding errors : V O) : R S O (V O) := do
  let cm ← callm d self "open" [] [("encoding", encoding), ("errors", errors)]
  withReturn d C cm (fun strm => callm d strm "read" [])

/-- `pathlib.PurePosixPath(d).parts` for each descendant, as an `Ext`-style callback. The
constructor runs inside `map(pathlib.PurePosixPath, descendants)` (`.parts` runs no user code),
so a `StopIteration` it raises (from a descendant's `__fspath__`) is the end of the `map` for the
`for` of the generator at `abc.py:124-126` (`FOR_ITER`), which then finishes: `names` ends and
the descendants after it are never converted. -/
abbrev PartsFn (S O : Type) := V O → R S O (List (V O))

/-- `next(names)` over `chain.from_iterable(PurePosixPath(p).parts for p in rest)`: the parts of
the descendants still to convert are computed one descendant at a time; a `StopIteration` from a
conversion ends the generator (`none`). Returns the next name and the state of the chain (the
parts left of the current descendant, the descendants left). -/
def chainNext (parts : PartsFn S O) :
    List (V O) → List (V O) → R S O (Option (V O × List (V O) × List (V O)))
  | p :: cur, rest => pure (some (p, cur, rest))
  | [], [] => pure none
  | [], x :: rest => fun s =>
    match parts x s with
    | (s1, .error e) => if e.isA "StopIteration" then (s1, .ok none) else (s1, .error e)
    | (s1, .ok ps) => chainNext parts ps rest s1
termination_by cur rest => (rest.length, cur.length)

/-- `list(names)`: the rest of the chain; a `StopIteration` from a conversion ends it there. -/
def chainRest (parts : PartsFn S O) : List (V O) → List (V O) → R S O (List (V O))
  | cur, [] => pure cur
  | cur, x :: rest => fun s =>
    match parts x s with
    | (s1, .error e) => if e.isA "StopIteration" then (s1, .ok cur) else (s1, .error e)
    | (s1, .ok ps) =>
      match chainRest parts ps rest s1 with
      | (s2, .ok r) => (s2, .ok (cur ++ r))
      | (s2, .error e) => (s2, .error e)

/-- Inside a generator, a `StopIteration` raised by the code it runs becomes
`RuntimeError('generator raised StopIteration')` (PEP 479, `Objects/genobject.c`). -/
def genGuard (x : R S O β) : R S O β :=
  catchC "StopIteration" x (fun _ => RE.raise (mkE "RuntimeError" "generator raised StopIteration"))

/-- The generator `(t for t in it if t.name == target)` run until its first item:
`none` when `it` is exhausted. Fuel bounds the iteration. -/
def findMatch (d : D S O) (target it : V O) : Nat → R S O (Option (V O))
  | 0 => RE.raise fuelE
  | n + 1 => do
    match ← d.next it with
    | none => pure none
    | some t =>
      if ← genGuard (do let nm ← d.getattr t "name"; eqTest d nm target) then pure (some t)
      else findMatch d target it n

/-- `Traversable.joinpath(*descendants)`, `abc.py:114-137`. -/
def travJoinpath (d : D S O) (parts : PartsFn S O) (fuel : Nat) (self : V O)
    (descendants : List (V O)) : R S O (V O) := do
  if descendants.isEmpty then pure self
  else
    match ← chainNext parts [] descendants with
    | none => RE.raise (mkE0 "StopIteration")
    | some (target, cur, rest) =>
      let c ← callm d self "iterdir" []
      let it ← d.iter c
      match ← findMatch d target it fuel with
      | none =>
        let l ← chainRest parts cur rest
        RE.raise (mkEA "TraversalError" [.str (u "Target not found during traversal."), target, .tup l])
      | some m =>
        let f ← d.getattr m "joinpath"
        let l ← chainRest parts cur rest
        d.call f l []

/-- `Traversable.__truediv__(child)`, `abc.py:139-143`: `self.joinpath(child)`. -/
def travTruediv (d : D S O) (self child : V O) : R S O (V O) := callm d self "joinpath" [child]

/-- `TraversableResources.open_resource(resource)`, `abc.py:179-180`. -/
def trOpenResource (d : D S O) (self resource : V O) : R S O (V O) := do
  let f ← callm d self "files" []
  let t ← callm d f "joinpath" [resource]
  callm d t "open" [.str (u "rb")]

/-- `TraversableResources.resource_path(resource)`, `abc.py:182-183`. -/
def trResourcePath (resource : V O) : R S O (V O) :=
  RE.raise (mkEA "FileNotFoundError" [resource])

/-- `TraversableResources.is_resource(path)`, `abc.py:185-186`. -/
def trIsResource (d : D S O) (self path : V O) : R S O (V O) := do
  let f ← callm d self "files" []
  let t ← callm d f "joinpath" [path]
  callm d t "is_file" []

/-- `TraversableResources.contents()`, `abc.py:188-189`: `(item.name for item in
self.files().iterdir())`; the generator's source is evaluated (and `iter()`ed) at once. -/
def trContents (d : D S O) (self : V O) : R S O (V O) := do
  let f ← callm d self "files" []
  let c ← callm d f "iterdir" []
  let it ← d.iter c
  pure (.nameGen it)

/-! ### `_common.py` -/

/-- `get_resource_reader(package)`, `_common.py:25-38`. -/
def getResourceReader (d : D S O) (package : V O) : R S O (V O) := do
  let spec ← d.getattr package "__spec__"
  let l ← d.getattr spec "loader"
  let reader ← getattrDflt d l "get_resource_reader"
  match reader with
  | .none => pure .none
  | _ =>
    let n ← d.getattr spec "name"
    d.call reader [n] []

/-- The message of `_assert_spec`, `_common.py:81-84`, around `format(package.__name__, '')`. -/
def assertSpecMsg (name : UStr) : UStr :=
  u "Cannot access resources for '" ++ name ++
    u "' as it does not appear to correspond to an importable module (its __spec__ is None)."

/-- `_assert_spec(package)`, `_common.py:74-84`. -/
def assertSpec (d : D S O) (package : V O) : R S O Unit := do
  match ← d.getattr package "__spec__" with
  | .none =>
    let n ← d.getattr package "__name__"
    let s ← d.fmt n
    RE.raise (mkEA "TypeError" [.str (assertSpecMsg s)])
  | _ => pure ()

/-- `from_package(package)`, `_common.py:87-98`. -/
def fromPackage (d : D S O) (package : V O) : R S O (V O) := do
  assertSpec d package
  let spec ← wrapSpec d package
  let l ← d.getattr spec "loader"
  let f ← d.getattr l "get_resource_reader"
  let n ← d.getattr spec "name"
  let reader ← d.call f [n] []
  callm d reader "files" []

/-- `_infer_caller()`, `_common.py:56-71`, given `inspect.stack()`: the frame of the first
entry whose `filename` differs from `stack[0].filename` and whose `function` is not
`'wrapper'` (`filterfalse(is_wrapper, filterfalse(is_this_file, stack))`, lazily, so
`is_wrapper` runs only on entries `is_this_file` let through); none: `StopIteration`. -/
def inferCallerFrom (d : D S O) (first : V O) :
    List (V O × V O × V O) → R S O (V O)
  | [] => RE.raise (mkE0 "StopIteration")
  | (fn, func, fr) :: rest => do
    if ← eqTest d fn first then inferCallerFrom d first rest
    else if ← eqTest d func (.str (u "wrapper")) then inferCallerFrom d first rest
    else pure fr

def inferCaller (d : D S O) (X : Ext S O) : R S O (V O) := do
  let st ← X.stack
  match st with
  | [] => RE.raise (mkE0 "StopIteration")
  | (fn0, _, _) :: _ => inferCallerFrom d fn0 st

/-- `resolve`'s registry: the default for `object` (`_common.py:41-43`), `str` (`:46-48`) and
`NoneType` (`:51-53`, the annotation `None`). -/
def resolveRegistry : List (String × Disp) := [("object", .dflt), ("str", .str), ("NoneType", .none)]

/-- `resolve(cand)`, `_common.py:41-53`, through `singledispatch`'s `wrapper`
(`Lib/functools.py:999-1003`): `dispatch(args[0].__class__)` (the `__class__` read and the
dispatch may raise), then the implementation chosen: the default returns `cand`; `str`:
`importlib.import_module(cand)`; `None`: `resolve(_infer_caller().f_globals['__name__'])`.
Fuel bounds the `None` recursion (a caller frame whose `__name__` is `None` again). -/
def resolve (d : D S O) (X : Ext S O) : Nat → V O → R S O (V O)
  | 0, _ => RE.raise fuelE
  | n + 1, cand => do
    let c ← d.getattr cand "__class__"
    match ← X.dispatch c resolveRegistry with
    | .dflt | .path => pure cand
    | .str => X.importModule cand
    | .none => do
      let fr ← inferCaller d X
      let g ← d.getattr fr "f_globals"
      let nm ← X.getitem g (.str (u "__name__"))
      resolve d X n nm

/-- `files(anchor=None)`, `_common.py:18-22`: `from_package(resolve(anchor))`. -/
def files (d : D S O) (X : Ext S O) (fuel : Nat) (anchor : V O) : R S O (V O) := do
  let m ← resolve d X fuel anchor
  fromPackage d m

/-! ### `_functional.py` -/

/-- `_get_encoding_arg(path_names, encoding)`, `_functional.py:66-78`; `none` is `_MISSING`. -/
def getEncodingArg (pathNames : List (V O)) (encoding : Option (V O)) : R S O (V O) :=
  match encoding with
  | none =>
    if pathNames.length > 1 then
      RE.raise (mkE "TypeError" "'encoding' argument required with multiple path names")
    else pure (.str (u "utf-8"))
  | some e => pure e

/-- `_get_resource(anchor, path_names)`, `_functional.py:81-84`. -/
def getResource (d : D S O) (X : Ext S O) (fuel : Nat) (anchor : V O) (pathNames : List (V O)) :
    R S O (V O) :=
  match anchor with
  | .none => RE.raise (mkE "TypeError" "anchor must be module or string, got None")
  | _ => do
    let t ← files d X fuel anchor
    callm d t "joinpath" pathNames

/-- `open_binary(anchor, *path_names)`, `:11-13`. -/
def openBinary (d : D S O) (X : Ext S O) (fuel : Nat) (anchor : V O) (names : List (V O)) :
    R S O (V O) := do
  let r ← getResource d X fuel anchor names
  callm d r "open" [.str (u "rb")]

/-- `open_text(anchor, *path_names, encoding=_MISSING, errors='strict')`, `:16-20`. -/
def openText (d : D S O) (X : Ext S O) (fuel : Nat) (anchor : V O) (names : List (V O))
    (encoding : Option (V O)) (errors : V O) : R S O (V O) := do
  let enc ← getEncodingArg names encoding
  let r ← getResource d X fuel anchor names
  callm d r "open" [.str (u "r")] [("encoding", enc), ("errors", errors)]

/-- `read_binary(anchor, *path_names)`, `:23-25`. -/
def readBinary (d : D S O) (X : Ext S O) (fuel : Nat) (anchor : V O) (names : List (V O)) :
    R S O (V O) := do
  let r ← getResource d X fuel anchor names
  callm d r "read_bytes" []

/-- `read_text(anchor, *path_names, encoding=_MISSING, errors='strict')`, `:28-32`. -/
def readText (d : D S O) (X : Ext S O) (fuel : Nat) (anchor : V O) (names : List (V O))
    (encoding : Option (V O)) (errors : V O) : R S O (V O) := do
  let enc ← getEncodingArg names encoding
  let r ← getResource d X fuel anchor names
  callm d r "read_text" [] [("encoding", enc), ("errors", errors)]

/-- A call `open_text(anchor, *path_names, encoding=..., errors=...)` binding the keyword-only
parameters: `encoding` omitted is `_MISSING` (`none`), `errors` omitted is `'strict'` (`:16`). -/
def openTextCall (d : D S O) (X : Ext S O) (fuel : Nat) (anchor : V O) (names : List (V O))
    (encoding errors : Option (V O)) : R S O (V O) :=
  openText d X fuel anchor names encoding (errors.getD (.str (u "strict")))

/-- A call `read_text(anchor, *path_names, encoding=..., errors=...)`, the same defaults
(`:28`). -/
def readTextCall (d : D S O) (X : Ext S O) (fuel : Nat) (anchor : V O) (names : List (V O))
    (encoding errors : Option (V O)) : R S O (V O) :=
  readText d X fuel anchor names encoding (errors.getD (.str (u "strict")))

/-- `is_resource(anchor, *path_names)`, `:40-48`: the `try` covers `_get_resource` too. -/
def isResource (d : D S O) (X : Ext S O) (fuel : Nat) (anchor : V O) (names : List (V O)) :
    R S O (V O) :=
  catchC "TraversalError" (do
    let r ← getResource d X fuel anchor names
    callm d r "is_file" []) (fun _ => pure (.bool false))

/-- The message `contents` warns with, `_functional.py:58-59`. -/
def contentsMsg : String :=
  "importlib.resources.contents is deprecated. Use files(anchor).iterdir() instead."

/-- `contents(anchor, *path_names)`, `:51-63`: the warning, then the generator, whose source
`_get_resource(...).iterdir()` is evaluated and `iter()`ed at once. -/
def contents (d : D S O) (X : Ext S O) (fuel : Nat) (anchor : V O) (names : List (V O)) :
    R S O (V O) := do
  X.warn "DeprecationWarning" contentsMsg 1
  let r ← getResource d X fuel anchor names
  let c ← callm d r "iterdir" []
  let it ← d.iter c
  pure (.nameGen it)

/-- One step of the generators this code builds (`childGen`, `nameGen`): `next(gen)`. -/
def genNext (d : D S O) : V O → R S O (Option (V O))
  | .emptyIt => pure none
  | .childGen reader it => do
    match ← d.next it with
    | none => pure none
    | some p => pure (some (.child reader p))
  | .nameGen it => do
    match ← d.next it with
    | none => pure none
    | some x => do let n ← genGuard (d.getattr x "name"); pure (some n)
  | v => d.next v

end PyLean.ImportSys.Rsrc
