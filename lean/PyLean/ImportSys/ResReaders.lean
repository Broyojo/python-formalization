import PyLean.ImportSys.Resources

/-!
`importlib.resources` (CPython 3.15.2), the rest of the bodies: `readers.py` (`FileReader`,
`ZipReader`, the `MultiplexedPath` methods that do not iterate, `NamespaceReader._resolve` and
its helpers, `_ensure_traversable`), `simple.py` (`SimpleReader.name`, `ResourceContainer.iterdir`,
`ResourceHandle.open`), and the context managers of `_common.py` (`_tempfile`, `_temp_file`,
`_is_present_dir`, `as_file` and its `pathlib.Path` registration, `_temp_path`, `_temp_dir`,
`_write_contents`) with `_functional.path`.

Every operation on an object goes through the dispatcher `d`, every function of another module
through `X` (`pathlib.Path`, `zipfile.Path`, `tempfile`, `os`, `str()`, `+`, `in`); the file
system is part of the state `S` and only those callbacks touch it.

A `with` statement on a `@contextlib.contextmanager` function is modelled by its *run*: `run
body` is the outcome of `with f(...) as x: return body(x)` (a suppressed exception gives
`None`). The generator frame of such a function is code in `RG`, whose exceptions carry whether
they are the exception thrown in at the `yield` (`true`: the with-block's own, which
`contextmanager.__exit__` re-raises as it is, `Lib/contextlib.py:141-176`) or arose in the frame
(`false`: a `StopIteration` leaving the frame becomes `RuntimeError`, PEP 479).
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

variable {S O β : Type}

/-! ### `readers.py` -/

/-- `FileReader.__init__(loader)`, `readers.py:22-23`: `pathlib.Path(loader.path).parent`. -/
def fileReaderInit (d : D S O) (X : Ext S O) (loader : V O) : R S O (V O) := do
  let p ← d.getattr loader "path"
  let q ← X.pathOf p
  let par ← d.getattr q "parent"
  pure (.fileReader par)

/-- `FileReader.resource_path(resource)` (`readers.py:25-31`) and
`NamespaceReader.resource_path(resource)` (`:175-181`), the same body:
`str(self.path.joinpath(resource))`. -/
def pathResourcePath (d : D S O) (X : Ext S O) (path resource : V O) : R S O (V O) := do
  let t ← callm d path "joinpath" [resource]
  let s ← X.strOf t
  pure (.str s)

def notEnough3 (i : Nat) : PE O :=
  mkE "ValueError" s!"not enough values to unpack (expected 3, got {i})"

def tooMany3 : Option Nat → PE O
  | some n => mkE "ValueError" s!"too many values to unpack (expected 3, got {n})"
  | none => mkE "ValueError" "too many values to unpack (expected 3)"

def nonIterable3 (tname : String) : PE O :=
  mkE "TypeError" s!"cannot unpack non-iterable {tname} object"

/-- Whether a value other than an opaque object is iterable (`tp_iter` set or a sequence): the
tuples/lists, `str`s, iterators and generators built here are; `None`, `bool`, `int`, the
classes, bound methods and the instances of the classes of these files are not. -/
def iterableV : V O → Bool
  | .tup _ | .str _ | .emptyIt | .childGen _ _ | .nameGen _ | .rcChain _ _ _ => true
  | _ => false

/-- `_, _, name = r` (`UNPACK_SEQUENCE 3`: the exact-tuple/list fast path, else
`_PyEval_UnpackIterableStackRef`, `Python/ceval.c:2357-2425`). An exact tuple or list built here
by its length; an exact `str` by its characters; a non-iterable value: `TypeError('cannot unpack
non-iterable X object')`. An opaque object: `iter()` (`PyObject_GetIter`); its `TypeError`
becomes that message when the type has no `tp_iter` and is not a sequence (`:2369-2377`), any
other exception propagates; then three `next`s (an end after `i` items: `not enough values
(expected 3, got i)`, an exception propagates), then a fourth: the end gives the third item, an
item `too many values to unpack (expected 3, got n)` for an exact list/tuple/dict of size `n > 3`
(`:2412-2421`) and `(expected 3)` otherwise. -/
def unpack3Last (d : D S O) (X : Ext S O) (r : V O) : R S O (V O) :=
  match r with
  | .tup [_, _, c] => pure c
  | .tup xs => if xs.length < 3 then RE.raise (notEnough3 xs.length) else RE.raise (tooMany3 (some xs.length))
  | .str cs => match cs with
    | [_, _, c] => pure (.str [c])
    | _ => if cs.length < 3 then RE.raise (notEnough3 cs.length) else RE.raise (tooMany3 none)
  | .obj o => do
    let it ← RE.catchIf (fun e => e.isA "TypeError") (d.iter r) (fun e =>
      match X.iterKind o with
      | .noIter t => RE.raise (nonIterable3 t)
      | _ => RE.raise e)
    match ← d.next it with
    | none => RE.raise (notEnough3 0)
    | some _ => match ← d.next it with
      | none => RE.raise (notEnough3 1)
      | some _ => match ← d.next it with
        | none => RE.raise (notEnough3 2)
        | some c => match ← d.next it with
          | none => pure c
          | some _ => match X.iterKind o with
            | .exact n => RE.raise (tooMany3 (if n > 3 then some n else none))
            | _ => RE.raise (tooMany3 none)
  | v => if iterableV v then do
      let it ← d.iter r
      match ← d.next it with
      | none => RE.raise (notEnough3 0)
      | some _ => match ← d.next it with
        | none => RE.raise (notEnough3 1)
        | some _ => match ← d.next it with
          | none => RE.raise (notEnough3 2)
          | some c => match ← d.next it with
            | none => pure c
            | some _ => RE.raise (tooMany3 none)
    else RE.raise (nonIterable3 v.tname)

/-- `ZipReader.__init__(loader, module)`, `readers.py:38-43`. -/
def zipReaderInit (d : D S O) (X : Ext S O) (loader module : V O) : R S O (V O) := do
  let p0 ← d.getattr loader "prefix"
  let pfx ← callm d p0 "replace" [.str (u "\\"), .str (u "/")]
  let ip ← callm d loader "is_package" [module]
  let pfx ← if ← d.truth ip then do
      let r ← callm d module "rpartition" [.str (u ".")]
      let name ← unpack3Last d X r
      let suf ← X.binop "+" name (.str (u "/"))
      X.binop "+=" pfx suf
    else pure pfx
  let ar ← d.getattr loader "archive"
  pure (.zipReader pfx ar)

/-- `ZipReader.files()`, `readers.py:59-60`: `zipfile.Path(self.archive, self.prefix)`. -/
def zipFiles (X : Ext S O) (pfx archive : V O) : R S O (V O) := X.zipPath archive pfx

/-- `ZipReader.open_resource(resource)`, `readers.py:45-49`: `super().open_resource(resource)`
(`TraversableResources.open_resource`, on this exact instance); a `KeyError` (or subclass)
becomes `FileNotFoundError(exc.args[0])` (an `IndexError` when it has no arguments). -/
def zipOpenResource (d : D S O) (self resource : V O) : R S O (V O) :=
  catchC "KeyError" (trOpenResource d self resource) (fun e =>
    match e.args with
    | a :: _ => RE.raise (mkEA "FileNotFoundError" [a])
    | [] => RE.raise (mkE "IndexError" "tuple index out of range"))

/-- `ZipReader.is_resource(path)`, `readers.py:51-57`:
`target = self.files().joinpath(path)`, then `target.is_file() and target.exists()`. -/
def zipIsResource (d : D S O) (self path : V O) : R S O (V O) := do
  let f ← callm d self "files" []
  let t ← callm d f "joinpath" [path]
  let r ← callm d t "is_file" []
  if ← d.truth r then callm d t "exists" [] else pure r

/-- `', '.join(parts)`. -/
def joinSep (sep : UStr) : List UStr → UStr
  | [] => []
  | [x] => x
  | x :: xs => x ++ sep ++ joinSep sep xs

/-- `MultiplexedPath.__repr__()`, `readers.py:131-133`: `', '.join(f"'{path}'" for path in
self._paths)` (the generator drained by `join` first, `format(path, '')` each; a
`StopIteration` inside it becomes `RuntimeError`), in `MultiplexedPath(...)`. -/
def mplexRepr (d : D S O) (paths : List (V O)) : R S O UStr := do
  let ss ← genGuard (paths.mapM d.fmt)
  pure (u "MultiplexedPath(" ++ joinSep (u ", ") (ss.map (fun t => u "'" ++ t ++ u "'")) ++ u ")")

/-- `MultiplexedPath.read_bytes()`, `read_text(*args, **kwargs)` and `open(*args, **kwargs)`
(`readers.py:85-89`, `:124-125`), the same body: `raise FileNotFoundError(f'{self} is not a
file')`; `format(self, '')` is `object.__format__`, i.e. `str(self)`, i.e. `__repr__`. -/
def mplexNotFile (d : D S O) (paths : List (V O)) : R S O (V O) := do
  let r ← mplexRepr d paths
  RE.raise (mkEA "FileNotFoundError" [.str (r ++ u " is not a file")])

/-- `MultiplexedPath.name`, `readers.py:127-129`: `self._paths[0].name`. -/
def mplexName (d : D S O) (paths : List (V O)) : R S O (V O) :=
  match paths with
  | p :: _ => d.getattr p "name"
  | [] => RE.raise (mkE "IndexError" "list index out of range")

/-- The offsets of the matches of `re.finditer(r'[\\/]', s)` (each one character). -/
def sepSpans (s : UStr) : List Nat :=
  (List.range s.length).filter (fun i => s[i]? = some 92 ∨ s[i]? = some 47)

/-- `s.replace('\\', '/')`. -/
def bsToSlash (s : UStr) : UStr := s.map (fun c => if c = 92 then 47 else c)

/-- `s.lstrip('/')`. -/
def lstripSlash : UStr → UStr
  | 47 :: r => lstripSlash r
  | s => s

/-- The arguments of `zipfile.Path(path_str[:match.start()], inner.lstrip('/'))` with
`inner = path_str[match.end():].replace('\\', '/') + '/'` (`readers.py:172-173`). -/
def zipCand (s : UStr) (i : Nat) : UStr × UStr :=
  (s.take i, lstripSlash (bsToSlash (s.drop (i + 1)) ++ u "/"))

/-- The exceptions `_resolve_zip_path` suppresses, `readers.py:166-171`. -/
def nsSuppressed : List String :=
  ["FileNotFoundError", "IsADirectoryError", "NotADirectoryError", "PermissionError"]

/-- `with contextlib.suppress(*cs): v = x`: `some v`, or `none` when suppressed. -/
def suppressOpt (d : D S O) (cs : List String) (x : R S O (V O)) : R S O (Option (V O)) :=
  RE.catchIf (fun _ => true) (do let v ← x; pure (some v)) (fun e => do
    let _ ← suppressExit d cs e
    pure none)

/-- `cand.is_dir()` tested in the generator `dirs` (`readers.py:155`). -/
def candIsDir (d : D S O) (c : V O) : R S O Bool :=
  genGuard (do let r ← callm d c "is_dir" []; d.truth r)

/-- The zip candidates of `_resolve_zip_path(path_str)` (`readers.py:163-173`), one match at a
time from the last, each tested by `dirs`: the first that is a directory, else `None`. A
suppressed `zipfile.Path` error skips that match; a `StopIteration` from it becomes
`RuntimeError` when it leaves the generator. -/
def nsZipLoop (d : D S O) (X : Ext S O) (s : UStr) : List Nat → R S O (V O)
  | [] => pure .none
  | i :: rest => do
    let (root, inner) := zipCand s i
    match ← genGuard (suppressOpt d nsSuppressed (X.zipPath (.str root) (.str inner))) with
    | none => nsZipLoop d X s rest
    | some c => if ← candIsDir d c then pure c else nsZipLoop d X s rest

/-- `NamespaceReader._resolve(path_str)` with `_candidate_paths` and `_resolve_zip_path`
(`readers.py:142-173`) for a `str` `path_str` (the parameter's annotated type):
`next((cand for cand in _candidate_paths(path_str) if cand.is_dir()), None)`. The first
candidate is `pathlib.Path(path_str)`; only when it is not a directory are the separators found
and the zip candidates made, from the last separator back. -/
def nsResolve (d : D S O) (X : Ext S O) (s : UStr) : R S O (V O) := do
  let c0 ← genGuard (X.pathOf (.str s))
  if ← candIsDir d c0 then pure c0
  else nsZipLoop d X s (sepSpans s).reverse

/-- `isinstance(v, str)` (`Objects/abstract.c:2603-2622`): an exact `str` or a `str` subclass
instance; otherwise `v.__class__` is read (an `AttributeError` is `False`, any other exception
propagates) and it is true when that is a `str` subclass other than `type(v)`. -/
def isStrInst (d : D S O) (X : Ext S O) (v : V O) : R S O Bool :=
  let fallback : R S O Bool :=
    catchC "AttributeError" (do let c ← d.getattr v "__class__"; pure (X.clsSubStr v c))
      (fun _ => pure false)
  match v with
  | .str _ => pure true
  | .obj o => if X.isStr o then pure true else fallback
  | _ => fallback

/-- The message `_ensure_traversable` warns with, `readers.py:197`. -/
def ensureMsg : String := "String arguments are deprecated. Pass a Traversable instead."

/-- `_ensure_traversable(path)`, `readers.py:187-202`. -/
def ensureTraversable (d : D S O) (X : Ext S O) (path : V O) : R S O (V O) := do
  if !(← isStrInst d X path) then pure path
  else
    X.warn "DeprecationWarning" ensureMsg 3
    X.pathOf path

/-! ### `simple.py` -/

/-- `SimpleReader.name`, `simple.py:45-47`: `self.package.split('.')[-1]`. -/
def simpleName (d : D S O) (X : Ext S O) (self : V O) : R S O (V O) := do
  let p ← d.getattr self "package"
  let parts ← callm d p "split" [.str (u ".")]
  X.getitem parts (.int (-1))

/-- `type.__call__`'s abstract-class check (`Objects/typeobject.c`, `object_new`) for
`ResourceHandle` (`simple.py:73-96`): `Traversable` (`abc.py:80-81`, `:162-163`) declares
`iterdir` and `name`
abstract and `ResourceHandle` defines neither, so `ResourceHandle(parent, name)` raises before
`__init__` runs (no user code). -/
def rhAbstractE : PE O := mkE "TypeError"
  "Can't instantiate abstract class ResourceHandle without an implementation for abstract methods 'iterdir', 'name'"

/-- The same for `ResourceContainer` (`simple.py:50-70`), which defines `iterdir` but not
`name`. -/
def rcAbstractE : PE O := mkE "TypeError"
  "Can't instantiate abstract class ResourceContainer without an implementation for abstract method 'name'"

/-- `TraversableReader.files()`, `simple.py:105-106`: `ResourceContainer(self)`, which the
abstract-class check refuses for every reader. -/
def travReaderFiles : R S O (V O) := RE.raise rcAbstractE

/-- `ResourceContainer.iterdir()`, `simple.py:64-67` (on an instance of a subclass that defines
`name`, the only kind there can be): the source `self.reader.resources` of the generator `files`
is read and `iter()`ed at once, then `self.reader.children()` is called and `map` `iter()`s it;
the result is `itertools.chain(files, dirs)`. -/
def rcIterdir (d : D S O) (self reader : V O) : R S O (V O) := do
  let rs ← d.getattr reader "resources"
  let it ← d.iter rs
  let ch ← callm d reader "children" []
  let it2 ← d.iter ch
  pure (.rcChain self it it2)

/-- `list()` of that chain: `map`'s items, each `ResourceContainer(child)` (refused by the
abstract-class check). Exceptions of the iterator propagate. -/
def rcDrainDirs (d : D S O) (it2 : V O) : R S O (List (V O)) := do
  match ← d.next it2 with
  | none => pure []
  | some _ => RE.raise rcAbstractE

/-- `list()` of the chain: the generator `files` first, whose item `ResourceHandle(self, name)`
is refused by the abstract-class check; when its iterator ends, `map`'s. -/
def rcDrain (d : D S O) (it it2 : V O) : R S O (List (V O)) := do
  match ← d.next it with
  | none => rcDrainDirs d it2
  | some _ => RE.raise rhAbstractE

/-- `ResourceHandle.open(mode='r', *args, **kwargs)`, `simple.py:88-92`, on the instance `self`
(of a concrete subclass, whose `name` is typically a property: its getter runs here).
`stream = self.parent.reader.open_binary(self.name)` evaluates, in bytecode order, `self.parent`,
`.reader`, the method lookup `.open_binary`, then the argument `self.name`, then the call; each
step may raise and stops the rest. Then `TextIOWrapper(stream, *args, **kwargs)` unless
`'b' in mode` (`str.__contains__` for an exact `str` mode, else the mode's `__contains__`). -/
def rhOpen (d : D S O) (X : Ext S O) (self mode : V O) (args : List (V O))
    (kw : List (String × V O)) : R S O (V O) := do
  let parent ← d.getattr self "parent"
  let reader ← d.getattr parent "reader"
  let f ← d.getattr reader "open_binary"
  let name ← d.getattr self "name"
  let stream ← d.call f [name] []
  let hasB ← match mode with
    | .str m => pure (m.contains 98)
    | _ => X.contains (.str (u "b")) mode
  if !hasB then X.textIO stream args kw else pure stream

/-- `h.open(*args, **kwargs)` on a `ResourceHandle` (subclass) instance `h`:
`def open(self, mode='r', *args, **kwargs)` (`simple.py:88`) bound (`mode` defaults to `'r'`),
then the body. -/
def rhOpenCall (d : D S O) (X : Ext S O) (self : V O) (args : List (V O))
    (kw : List (String × V O)) : R S O (V O) :=
  callBound (sigXMode "ResourceHandle.open" "self") (self :: args) kw (fun b =>
    rhOpen d X self (b.pos.getD 1 .none) b.rest b.kws)

/-- What `self.<attr> = v` (`PyObject_GenericSetAttr`) finds on the class of the instance. -/
inductive SetSlot (S O : Type) where
  /-- No data descriptor: stored in the instance `__dict__` (no user code). -/
  | dict
  /-- A `property` without a setter, such as one overriding the abstract property
  `Traversable.name` (`abc.py:161-163`); its name (the getter's `__name__`), if it has one. -/
  | roProp (pname : Option String)
  /-- A data descriptor whose `__set__` runs (user code). -/
  | desc (set : V O → R S O Unit)

/-- `property.__set__` without a setter (`Objects/descrobject.c:1731-1761`); `qn` is the
instance's type's `__qualname__` (`%R` of it: quoted). -/
def noSetterE (pname : Option String) (qn : String) : PE O :=
  match pname with
  | some p => mkE "AttributeError" s!"property '{p}' of '{qn}' object has no setter"
  | none => mkE "AttributeError" s!"property of '{qn}' object has no setter"

def setAttrSlot (qn : String) (sl : SetSlot S O) (v : V O) : R S O Unit :=
  match sl with
  | .dict => pure ()
  | .roProp p => RE.raise (noSetterE p qn)
  | .desc f => f v

/-- `C(*args, **kwargs)` for a concrete subclass `C` (`__qualname__` `qn`) of `ResourceHandle`
that defines neither `__new__` nor `__init__` (`ResourceHandle` itself is abstract,
`rhAbstractE`): `ResourceHandle.__init__(self, parent, name)` (`simple.py:78-80`) bound, then
`self.parent = parent` and `self.name = name` through what `C` has for each name (`ps`, `ns`).
The instance is `resHandle parent name`. -/
def rhInit (qn : String) (ps ns : SetSlot S O) (args : List (V O)) (kw : List (String × V O)) :
    R S O (V O) :=
  callBound (sigInit2 "ResourceHandle.__init__" "parent" "name") (.none :: args) kw (fun b => do
    let p := b.pos.getD 1 .none
    let n := b.pos.getD 2 .none
    setAttrSlot qn ps p
    setAttrSlot qn ns n
    pure (.resHandle p n))

/-! ### `_common.py`: the context managers -/

/-- Code in a generator frame: an exception carries `true` when it is the one thrown in at the
`yield`, `false` when it arose in the frame. -/
def RG (S O β : Type) : Type := S → S × Except (Bool × PE O) β

instance : Monad (RG S O) where
  pure a s := (s, .ok a)
  bind x f s :=
    match x s with
    | (s1, .ok a) => f a s1
    | (s1, .error e) => (s1, .error e)

@[simp] theorem RG.pure_apply (a : β) (s : S) : (pure a : RG S O β) s = (s, .ok a) := rfl
@[simp] theorem RG.bind_apply {γ : Type} (x : RG S O β) (f : β → RG S O γ) (s : S) :
    (x >>= f) s = (match x s with
      | (s1, .ok a) => f a s1
      | (s1, .error e) => (s1, .error e)) := rfl

/-- Code run by the frame itself. -/
def RG.lift (x : R S O β) : RG S O β := fun s =>
  match x s with
  | (s1, .ok a) => (s1, .ok a)
  | (s1, .error e) => (s1, .error (false, e))

/-- `yield v` where the with-block is `body`: its exception is thrown in at the `yield`. -/
def RG.yieldB (body : V O → R S O (V O)) (v : V O) : RG S O (V O) := fun s =>
  match body v s with
  | (s1, .ok r) => (s1, .ok r)
  | (s1, .error e) => (s1, .error (true, e))

/-- `try: x finally: fin`: `fin` runs on both paths; its exception replaces `x`'s. -/
def RG.tryFinally (fin : RG S O Unit) (x : RG S O β) : RG S O β := fun s =>
  match x s with
  | (s1, r) =>
    match fin s1 with
    | (s2, .ok _) => (s2, r)
    | (s2, .error e) => (s2, .error e)

/-- `try: x except C: pass` in a frame. -/
def RG.catchPass (c : String) (x : RG S O Unit) : RG S O Unit := fun s =>
  match x s with
  | (s1, .error (f, e)) => if e.isA c then (s1, .ok ()) else (s1, .error (f, e))
  | (s1, .ok a) => (s1, .ok a)

/-- How a one-`yield` generator frame ends. -/
inductive GOut (O : Type) where
  /-- Ended without reaching the `yield`. -/
  | noYield
  /-- Reached it; the with-block's exception was suppressed in the frame. -/
  | suppressed
  /-- Reached it; the with-block returned `r`. -/
  | done (r : V O)

/-- PEP 479 on an exception leaving the frame, then `contextmanager`'s unwrapping. -/
def pep479 (fe : Bool × PE O) : PE O :=
  if !fe.1 && fe.2.isA "StopIteration" then mkE "RuntimeError" "generator raised StopIteration"
  else fe.2

/-- The run of a `@contextmanager` whose generator frame is `frame`
(`_GeneratorContextManager.__enter__`/`__exit__`, `Lib/contextlib.py:132-176`): no `yield` is
`RuntimeError("generator didn't yield")`, a suppressed with-block exception gives `None`. -/
def runGen (frame : RG S O (GOut O)) : R S O (V O) := fun s =>
  match frame s with
  | (s1, .ok .noYield) => (s1, .error (mkE "RuntimeError" "generator didn't yield"))
  | (s1, .ok .suppressed) => (s1, .ok .none)
  | (s1, .ok (.done r)) => (s1, .ok r)
  | (s1, .error fe) => (s1, .error (pep479 fe))

/-- `try: _os_remove(raw_path) except FileNotFoundError: pass` (`_common.py:122-125`). -/
def removeFrame (d : D S O) (osrm raw : V O) : RG S O Unit :=
  RG.catchPass "FileNotFoundError" (RG.lift (do let _ ← d.call osrm [raw] []; pure ()))

/-- The generator frame of `_tempfile(reader, suffix, *, _os_remove)`, `_common.py:113-125`. -/
def tempfileFrame (d : D S O) (X : Ext S O) (reader suffix osrm : V O) (body : V O → R S O (V O)) :
    RG S O (GOut O) := do
  let (fd, raw) ← RG.lift (X.mkstemp suffix)
  RG.tryFinally (removeFrame d osrm raw) (do
    RG.tryFinally (RG.lift (X.osClose fd)) (RG.lift (do
      let data ← d.call reader [] []
      X.osWrite fd data))
    let p ← RG.lift (X.pathOf raw)
    let r ← RG.yieldB body p
    pure (GOut.done r))

/-- `with _tempfile(reader, suffix, _os_remove=osrm) as p: return body(p)`. -/
def tempfileRun (d : D S O) (X : Ext S O) (reader suffix osrm : V O) (body : V O → R S O (V O)) :
    R S O (V O) :=
  runGen (tempfileFrame d X reader suffix osrm body)

/-- `def _tempfile(reader, suffix='', *, _os_remove=os.remove)` (`_common.py:102-109`); the
default of `_os_remove` is the function `os.remove` as the `def` evaluated it (`X.osRemove`). -/
def sigTempfile (osRemove : V O) : Sig O :=
  { qn := "_tempfile", pos := [("reader", none), ("suffix", some (.str []))],
    kwonly := [("_os_remove", some osRemove)] }

/-- `with _tempfile(*args, **kwargs) as p: return body(p)`: `@contextmanager`'s helper builds the
generator at once (`Lib/contextlib.py:105`, `self.gen = func(*args, **kwds)`), so a binding error
is raised by the call, before `mkstemp`. -/
def tempfileCall (d : D S O) (X : Ext S O) (args : List (V O)) (kw : List (String × V O))
    (body : V O → R S O (V O)) : R S O (V O) :=
  callBound (sigTempfile X.osRemove) args kw (fun b =>
    tempfileRun d X (b.pos.getD 0 .none) (b.pos.getD 1 .none) (b.kwo.getD 0 .none) body)

/-- `_temp_file(path)`, `_common.py:128-129`: `_tempfile(path.read_bytes, suffix=path.name)`
(the two attributes read when it is called, in that order); its run. -/
def tempFileRun (d : D S O) (X : Ext S O) (path : V O) (body : V O → R S O (V O)) :
    R S O (V O) := do
  let rb ← d.getattr path "read_bytes"
  let nm ← d.getattr path "name"
  tempfileCall d X [rb] [("suffix", nm)] body

/-- `_is_present_dir(path)`, `_common.py:132-142`: `path.is_dir()` (its object, not forced to
`bool`) inside `suppress(FileNotFoundError)`; suppressed: `False`. -/
def isPresentDir (d : D S O) (path : V O) : R S O (V O) :=
  RE.catchIf (fun _ => true) (callm d path "is_dir" []) (fun e => do
    let _ ← suppressExit d ["FileNotFoundError"] e
    pure (.bool false))

/-- A `with cm as x: inner(x)` statement inside a frame: `.inr v`, or `.inl f` when `__exit__`
suppressed an exception (`f` its origin). -/
def RG.withCM (d : D S O) (C : CM S O) (cm : V O) (inner : V O → RG S O β) :
    RG S O (Sum Bool β) := fun s =>
  match C.enter cm s with
  | (s1, .error e) => (s1, .error (false, e))
  | (s1, .ok x) =>
    match inner x s1 with
    | (s2, .ok v) =>
      match C.exit cm none s2 with
      | (s3, .ok _) => (s3, .ok (.inr v))
      | (s3, .error e) => (s3, .error (false, e))
    | (s2, .error (f, e)) =>
      match C.exit cm (some e) s2 with
      | (s3, .error e') => (s3, .error (false, e'))
      | (s3, .ok r) =>
        match d.truth r s3 with
        | (s4, .error e') => (s4, .error (false, e'))
        | (s4, .ok true) => (s4, .ok (.inl f))
        | (s4, .ok false) => (s4, .error (f, e))

/-- The end of a frame whose last statement is a `with` holding the `yield`: a suppressed
with-block exception is `suppressed`, a suppressed frame exception means no `yield`. -/
def endWith : Sum Bool (GOut O) → GOut O
  | .inr g => g
  | .inl true => .suppressed
  | .inl false => .noYield

/-- The generator frame of `_temp_path(dir)`, `_common.py:163-169`:
`with dir as result: yield pathlib.Path(result)`. -/
def tempPathFrame (d : D S O) (X : Ext S O) (C : CM S O) (dir : V O) (body : V O → R S O (V O)) :
    RG S O (GOut O) := do
  let w ← RG.withCM d C dir (fun result => do
    let p ← RG.lift (X.pathOf result)
    let r ← RG.yieldB body p
    pure (GOut.done r))
  pure (endWith w)

/-- `with _temp_path(dir) as p: return body(p)`. -/
def tempPathRun (d : D S O) (X : Ext S O) (C : CM S O) (dir : V O) (body : V O → R S O (V O)) :
    R S O (V O) :=
  runGen (tempPathFrame d X C dir body)

mutual
/-- `_write_contents(target, source)`, `_common.py:183-191`, and its loop over
`source.iterdir()`; fuel bounds the recursion. `target.joinpath(source.name)` looks the method
up before reading the name; `child.write_bytes(source.read_bytes())` looks `write_bytes` up
before calling `read_bytes`. -/
def writeContents (d : D S O) : Nat → V O → V O → R S O (V O)
  | 0, _, _ => RE.raise fuelE
  | n + 1, target, source => do
    let jp ← d.getattr target "joinpath"
    let nm ← d.getattr source "name"
    let child ← d.call jp [nm] []
    let isd ← callm d source "is_dir" []
    if ← d.truth isd then
      let _ ← callm d child "mkdir" []
      let c ← callm d source "iterdir" []
      let it ← d.iter c
      writeLoop d n child it
    else
      let wb ← d.getattr child "write_bytes"
      let data ← callm d source "read_bytes" []
      let _ ← d.call wb [data] []
    pure child

def writeLoop (d : D S O) : Nat → V O → V O → R S O Unit
  | 0, _, _ => RE.raise fuelE
  | n + 1, child, it => do
    match ← d.next it with
    | none => pure ()
    | some item => do
      let _ ← writeContents d n child item
      writeLoop d n child it
end

/-- `_temp_dir`'s frame from `_temp_path(td).__enter__()` on: `td.__enter__()`, `Path(result)`,
and the `with` block holding this frame's `yield`, inside `_temp_path`'s `with td`. -/
def tempDirAfter (d : D S O) (X : Ext S O) (C : CM S O) (fuel : Nat) (path : V O)
    (body : V O → R S O (V O)) (td : V O) : RG S O (GOut O) :=
  fun s =>
    match C.enter td s with
    | (s1, .error e) => (s1, .error (false, pep479 (false, e)))
    | (s1, .ok result) =>
      let afterYield : RG S O (GOut O) := fun t =>
        match X.pathOf result t with
        | (t1, .error e) =>
          -- in `_temp_path`'s `with td`: `td.__exit__(e)`; suppressed: no `yield` there
          match C.exit td (some e) t1 with
          | (t2, .error e') => (t2, .error (false, pep479 (false, e')))
          | (t2, .ok r) =>
            match d.truth r t2 with
            | (t3, .error e') => (t3, .error (false, pep479 (false, e')))
            | (t3, .ok true) => (t3, .error (false, mkE "RuntimeError" "generator didn't yield"))
            | (t3, .ok false) => (t3, .error (false, pep479 (false, e)))
        | (t1, .ok tp) =>
          -- this frame's `with` block: `yield _write_contents(temp_dir, path)`
          let blk : RG S O (GOut O) := do
            let w ← RG.lift (writeContents d fuel tp path)
            let r ← RG.yieldB body w
            pure (GOut.done r)
          match blk t1 with
          | (t2, .ok g) =>
            -- `_temp_path`'s `__exit__(None)`: its frame leaves `with td` normally
            match C.exit td none t2 with
            | (t3, .ok _) => (t3, .ok g)
            | (t3, .error e') => (t3, .error (false, pep479 (false, e')))
          | (t2, .error (f, e)) =>
            -- thrown into `_temp_path` at its `yield`: `td.__exit__(e)`
            match C.exit td (some e) t2 with
            | (t3, .error e') => (t3, .error (false, pep479 (false, e')))
            | (t3, .ok r) =>
              match d.truth r t3 with
              | (t4, .error e') => (t4, .error (false, pep479 (false, e')))
              | (t4, .ok true) => (t4, .ok (endWith (.inl f)))
              | (t4, .ok false) => (t4, .error (f, e))
      afterYield s1

/-- The generator frame of `_temp_dir(path)`, `_common.py:172-180`: `assert path.is_dir()`, then
`with _temp_path(tempfile.TemporaryDirectory()) as temp_dir: yield _write_contents(temp_dir,
path)`, where `_temp_path`'s own generator is driven by `contextmanager` inside this frame: its
`with dir as result` wraps `pathlib.Path(result)` and everything this frame does at and after
its `yield`. -/
def tempDirFrame (d : D S O) (X : Ext S O) (C : CM S O) (fuel : Nat) (path : V O)
    (body : V O → R S O (V O)) : RG S O (GOut O) := do
  let a ← RG.lift (callm d path "is_dir" [])
  if !(← RG.lift (d.truth a)) then RG.lift (RE.raise (mkE0 "AssertionError"))
  let td ← RG.lift X.tempDir
  tempDirAfter d X C fuel path body td

/-- `with _temp_dir(path) as p: return body(p)`. -/
def tempDirRun (d : D S O) (X : Ext S O) (C : CM S O) (fuel : Nat) (path : V O)
    (body : V O → R S O (V O)) : R S O (V O) :=
  runGen (tempDirFrame d X C fuel path body)

/-- `as_file`'s registry: the default for `object` (`_common.py:145-151`) and `pathlib.Path`
(`:154-160`). -/
def asFileRegistry : List (String × Disp) := [("object", .dflt), ("Path", .path)]

/-- `with as_file(path) as p: return body(p)`: `singledispatch` reads `path.__class__` and
dispatches; the `pathlib.Path` registration (a `@contextmanager` whose frame is `yield path`)
runs the block on `path` itself; the default evaluates `_is_present_dir(path)` and its truth,
then uses `_temp_dir(path)` or `_temp_file(path)`. -/
def asFileRun (d : D S O) (X : Ext S O) (C : CM S O) (fuel : Nat) (path : V O)
    (body : V O → R S O (V O)) : R S O (V O) := do
  let c ← d.getattr path "__class__"
  match ← X.dispatch c asFileRegistry with
  | .path => runGen (do let r ← RG.yieldB body path; pure (GOut.done r))
  | _ => do
    let b ← isPresentDir d path
    if ← d.truth b then tempDirRun d X C fuel path body
    else tempFileRun d X path body

/-- `with _functional.path(anchor, *path_names) as p: return body(p)`, `_functional.py:35-37`:
`as_file(_get_resource(anchor, path_names))`. -/
def pathRun (d : D S O) (X : Ext S O) (C : CM S O) (fuel : Nat) (anchor : V O)
    (names : List (V O)) (body : V O → R S O (V O)) : R S O (V O) := do
  let r ← getResource d X fuel anchor names
  asFileRun d X C fuel r body

end PyLean.ImportSys.Rsrc
