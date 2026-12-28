import PyLean.CoreLibs.Operator.NameCut
import PyLean.ImportSys.RunBase
import PyLean.ImportSys.Pyc

/-!
`Lib/pkgutil.py`, CPython 3.15.2: `read_code`, `get_importer`, `iter_importers`,
`iter_modules`, `iter_importer_modules` with its two registered implementations
`_iter_file_finder_modules` and `iter_zipimport_modules`, `walk_packages`, `extend_path`,
`get_data`, and `resolve_name` (`ImportSys/ResolveName.lean`).

Generators are modelled as the `for` loop that consumes them: a generator function takes the
loop body `k : σ → item → RM U σ` (the consumer, which may raise and change the state at each
`yield`) and the loop-carried state `σ`, and runs the body at each `yield`. A consumer that
stops early (`break`, `close()`) is a body raising at that `yield`. `yield from g` is running
`g` with the same body.

Scope (besides `RunBase`): `os.sep` is `/` (POSIX); module names produced by an importer's
`iter_modules` method are `str` (another object is the `<scope>` marker), and so are
`FileFinder.path` (or `None`), `zipimporter.archive` and `.prefix`; `__path__` items and
`ModuleInfo.name`s compare as `str`. `import inspect` / `import marshal` inside the functions
always succeed.
-/

namespace PyLean.ImportSys.Run

variable {U σ α : Type}

/-- Not Python behaviour: a case outside the stated scope. -/
def scopeE (what : String) : PExc := { mro := ["<scope>"], msg := what }

/-! ### Strings and paths -/

/-- Python's `str` order: code points, lexicographic. -/
def strLt (a b : String) : Bool := decide (a.toList.map Char.toNat < b.toList.map Char.toNat)

/-- Insertion into a sorted list: after every item not greater (a stable sort). -/
def insertBy (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: r => if lt x y then x :: y :: r else y :: insertBy lt x r

/-- `sorted(l)` for a strict order `lt` (stable). -/
def sortBy (lt : α → α → Bool) : List α → List α
  | [] => []
  | x :: r => insertBy lt x (sortBy lt r)

/-- The order of `(-len(suffix), suffix)` tuples: longer first, then by `str` order. -/
def sfxLt (a b : String) : Bool :=
  a.length > b.length || (a.length == b.length && strLt a b)

/-- `str.split(c)` for one character. -/
def splitC (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: r =>
    if x = c then [] :: splitC c r
    else match splitC c r with
      | p :: ps => (x :: p) :: ps
      | [] => [[x]]

def splitStr (c : Char) (s : String) : List String := (splitC c s.toList).map String.ofList

/-- `os.path.basename(p)`, `Lib/posixpath.py:167-171`: the text after the last `/`. -/
def basename (p : String) : String :=
  match rfindChar '/' p.toList with
  | some i => String.ofList (p.toList.drop (i + 1))
  | none => p

/-- `s.rstrip(c)`. -/
def rstripC (c : Char) (s : String) : String :=
  String.ofList ((s.toList.reverse.dropWhile (· = c)).reverse)

/-- `os.path.dirname(p)` for a `str`, `Lib/posixpath.py:177-185`: `head = p[:p.rfind('/') + 1]`,
then trailing `/` stripped unless `head` is all `/`. -/
def dirname (p : String) : String :=
  let i := match rfindChar '/' p.toList with | some i => i + 1 | none => 0
  let head := String.ofList (p.toList.take i)
  if !head.isEmpty && head.toList.any (· != '/') then rstripC '/' head else head

/-- `os.path.join(a, *p)` for `str`s, `Lib/posixpath.py:73-93`. -/
def joinStep (path b : String) : String :=
  if startsWith b "/" || path.isEmpty then b
  else if endsWith path "/" then path ++ b
  else path ++ "/" ++ b

def joinAll (a : String) (p : List String) : String := p.foldl joinStep a

/-- `inspect.getmodulename(path)`, `Lib/inspect.py:877-887`: the basename, the first suffix of
`importlib.machinery.all_suffixes()` (sorted longest first, then by `str` order) it ends with,
and `fname[:-len(suffix)]` (`fname[:0]`, empty, for an empty suffix); `None` when none matches. -/
def getmodulename (sfx : List String) (path : String) : Option String :=
  let fname := basename path
  match (sortBy sfxLt sfx).find? (fun x => endsWith fname x) with
  | some x => some (if x.length = 0 then "" else dropRight fname x.length)
  | none => none

/-! ### `read_code` -/

/-- `read_code(stream)`, `Lib/pkgutil.py:27-37`: `stream.read(4)`; not `MAGIC_NUMBER` → `None`;
`stream.read(12)` (result discarded); `marshal.load(stream)`. -/
def readCode (O : Ops U) (stream : Obj) : RM U Obj := do
  let magic ← O.read stream (some 4)
  if magic != Pyc.MAGIC then pure .none
  else do
    let _ ← O.read stream (some 12)
    O.marshalLoad stream

/-! ### Iteration over a sequence -/

/-- What a `for` loop iterates: a list built by this code, the live `sys.path` or
`sys.meta_path`, or any object (through `Ops.item`). -/
inductive Src where
  | list (l : List Obj)
  | sysPath
  | sysMeta
  | obj (o : Obj)

/-- The `n`-th value of the loop: list iteration re-reads the list (a `list_iterator`). -/
def srcItem (O : Ops U) : Src → Nat → RM U (Option Obj)
  | .list l, n => pure l[n]?
  | .sysPath, n => fun s => (s, .ok s.path[n]?)
  | .sysMeta, n => fun s => (s, .ok s.metaPath[n]?)
  | .obj o, n => O.item o n

/-- `for x in src: acc = body(acc, x)`, from the `n`-th value. -/
def forSrc (O : Ops U) (src : Src) (body : σ → Obj → RM U σ) : Nat → Nat → σ → RM U σ
  | 0, _, _ => raise fuelE
  | f + 1, n, acc => do
    let x ← srcItem O src n
    match x with
    | none => pure acc
    | some v => do
      let acc ← body acc v
      forSrc O src body f (n + 1) acc

/-! ### `get_importer` and `iter_importers` -/

/-- The `for path_hook in sys.path_hooks` loop of `get_importer`, `:226-234`, from hook `n`:
the end of the list is the `else` (`None`); a hook's `ImportError` goes on to the next hook,
other exceptions propagate; a result is stored with `sys.path_importer_cache.setdefault` and
returned (the stored value may be another one, put there by the hook). -/
def hookLoop (O : Ops U) (item : String) : Nat → Nat → RM U Obj
  | 0, _ => raise fuelE
  | f + 1, n => fun s =>
    match s.hooks[n]? with
    | none => (s, .ok .none)
    | some h =>
      match O.call h [.str item] s with
      | (s1, .ok imp) =>
        ({ s1 with pic := if (lk item s1.pic).isSome then s1.pic else setK item imp s1.pic },
          .ok imp)
      | (s1, .error e) =>
        if e.isA "ImportError" then hookLoop O item f (n + 1) s1 else (s1, .error e)

/-- `sys.path_importer_cache[p]` (`none`: `KeyError`). -/
def picGet (p : String) : RM U (Option Obj) := fun s => (s, .ok (lk p s.pic))

/-- `get_importer(path_item)`, `Lib/pkgutil.py:213-235`: `os.fsdecode`, then the cached value
of `sys.path_importer_cache` (even `None`), else the hooks. -/
def getImporter (O : Ops U) (fuel : Nat) (pathItem : Obj) : RM U Obj := do
  let p ← O.fsdecode pathItem
  let c ← picGet p
  match c with
  | some imp => pure imp
  | none => hookLoop O p fuel 0

/-- `iter_importers(fullname)`, `Lib/pkgutil.py:238-264`, run with loop body `k`. -/
def iterImporters (O : Ops U) (fuel : Nat) (fullname : String) (k : σ → Obj → RM U σ)
    (acc : σ) : RM U σ :=
  if startsWith fullname "." then
    raise (mkE "ImportError" s!"Relative module name {pyRepr fullname} not supported")
  else if containsC fullname '.' then do
    let pkg ← O.importModule (rpartition0 fullname)
    let path ← getattrD O pkg "__path__" .none
    if path = .none then pure acc
    else forSrc O (.obj path) (fun a item => do let i ← getImporter O fuel item; k a i) fuel 0 acc
  else do
    let acc ← forSrc O .sysMeta k fuel 0 acc
    forSrc O .sysPath (fun a item => do let i ← getImporter O fuel item; k a i) fuel 0 acc

/-! ### `iter_importer_modules` and its implementations -/

/-- One `(name, ispkg)` an importer yields. -/
abbrev NP := String × Obj

/-- The loop of `_iter_file_finder_modules`, `:144-169`, over the sorted file names of
directory `dir`, with the `yielded` names. -/
def ffLoop (O : Ops U) (dir pre : String) (k : σ → NP → RM U σ) :
    List String → List String → σ → RM U σ
  | [], _, acc => pure acc
  | fn :: rest, yielded, acc =>
    let modname := getmodulename O.suffixes fn
    if modname = some "__init__" || (match modname with | some m => yielded.contains m | none => false)
    then ffLoop O dir pre k rest yielded acc
    else
      let path := joinAll dir [fn]
      let falsy := match modname with | some m => m.isEmpty | none => true
      -- `:167-169`: yield when `modname` is a non-empty name without a dot
      let final (m : Option String) (ispkg : Bool) : RM U σ :=
        match m with
        | some m =>
          if !m.isEmpty && !containsC m '.' then do
            let acc ← k acc (pre ++ m, .bool ispkg)
            ffLoop O dir pre k rest (yielded ++ [m]) acc
          else ffLoop O dir pre k rest yielded acc
        | none => ffLoop O dir pre k rest yielded acc
      if falsy then do
        -- `:152`: `not modname and os.path.isdir(path) and '.' not in fn`
        let d ← O.isdir path
        if d && !containsC fn '.' then do
          let dc ← tryE (O.listdir path)
            (fun e => if e.isA "OSError" then pure [] else raise e)
          if dc.any (fun f => getmodulename O.suffixes f = some "__init__") then final (some fn) true
          else ffLoop O dir pre k rest yielded acc
        else final modname false
      else final modname false

/-- `_iter_file_finder_modules(importer, prefix)`, `Lib/pkgutil.py:131-169`: `importer.path`
`None` or not a directory → nothing; `os.listdir` (`OSError` → no names), sorted; then the
loop. -/
def iterFileFinder (O : Ops U) (imp : Obj) (pre : String) (k : σ → NP → RM U σ) (acc : σ) :
    RM U σ := do
  let p ← O.getAttr imp "path"
  match p with
  | .none => pure acc
  | .str dir => do
    let d ← O.isdir dir
    if !d then pure acc
    else do
      let fns ← tryE (O.listdir dir) (fun e => if e.isA "OSError" then pure [] else raise e)
      ffLoop O dir pre k (sortBy strLt fns) [] acc
  | _ => raise (scopeE "FileFinder.path not a str")

/-- The loop of `iter_zipimport_modules`, `:185-205`. -/
def zipLoop (O : Ops U) (pfx pre : String) (k : σ → NP → RM U σ) :
    List String → List String → σ → RM U σ
  | [], _, acc => pure acc
  | fn :: rest, yielded, acc =>
    if !startsWith fn pfx then zipLoop O pfx pre k rest yielded acc
    else
      let parts := splitStr '/' (String.ofList (fn.toList.drop pfx.length))
      let step2 : RM U (List String × σ) :=
        match parts with
        | [a, b] =>
          if startsWith b "__init__.py" && !yielded.contains a then do
            let acc ← k acc (pre ++ a, .bool true)
            pure (yielded ++ [a], acc)
          else pure (yielded, acc)
        | _ => pure (yielded, acc)
      do
        let (yielded, acc) ← step2
        match parts with
        | [p] =>
          match getmodulename O.suffixes p with
          | some m =>
            if m = "__init__" then zipLoop O pfx pre k rest yielded acc
            else if !m.isEmpty && !containsC m '.' && !yielded.contains m then do
              let acc ← k acc (pre ++ m, .bool false)
              zipLoop O pfx pre k rest (yielded ++ [m]) acc
            else zipLoop O pfx pre k rest yielded acc
          | none => zipLoop O pfx pre k rest yielded acc
        | _ => zipLoop O pfx pre k rest yielded acc

/-- `iter_zipimport_modules(importer, prefix)`, `Lib/pkgutil.py:179-205`:
`sorted(zipimport._zip_directory_cache[importer.archive])`, then `importer.prefix`. -/
def iterZip (O : Ops U) (imp : Obj) (pre : String) (k : σ → NP → RM U σ) (acc : σ) :
    RM U σ := do
  let a ← O.getAttr imp "archive"
  match a with
  | .str arch => do
    let keys ← O.zipKeys arch
    let p ← O.getAttr imp "prefix"
    match p with
    | .str pfx => zipLoop O pfx pre k (sortBy strLt keys) [] acc
    | _ => raise (scopeE "zipimporter.pre not a str")
  | _ => raise (scopeE "zipimporter.archive not a str")

/-- The default `iter_importer_modules(importer, prefix)`, `Lib/pkgutil.py:123-127`: no
`iter_modules` attribute → `[]`; else `importer.iter_modules(prefix)`, iterated, each value
unpacked into `name, ispkg`. -/
def iterGeneric (O : Ops U) (fuel : Nat) (imp : Obj) (pre : String) (k : σ → NP → RM U σ)
    (acc : σ) : RM U σ := do
  let h ← hasattrM O imp "iter_modules"
  if !h then pure acc
  else do
    let it ← callM O imp "iter_modules" [.str pre]
    forSrc O (.obj it) (fun a x => do
      let (n, ispkg) ← O.unpack2 x
      match n with
      | .str n => k a (n, ispkg)
      | _ => raise (scopeE "module name not a str")) fuel 0 acc

/-- `iter_importer_modules(importer, prefix)`: `singledispatch` on the importer's type,
`:171-172`, `:207`. -/
def iterImporterModules (O : Ops U) (fuel : Nat) (imp : Obj) (pre : String)
    (k : σ → NP → RM U σ) (acc : σ) : RM U σ :=
  match O.kindOf imp with
  | .fileFinder => iterFileFinder O imp pre k acc
  | .zip => iterZip O imp pre k acc
  | .other => iterGeneric O fuel imp pre k acc

/-! ### `iter_modules` and `walk_packages` -/

/-- `ModuleInfo(module_finder, name, ispkg)`. -/
structure ModInfo where
  finder : Obj
  name : String
  ispkg : Obj
  deriving Repr, DecidableEq

/-- The `path` argument: `None`, a `str`, a list (its items), or another object (iterated
through `Ops.item`; for `extend_path`, not a list). -/
inductive PathArg where
  | none
  | str (s : String)
  | list (l : List Obj)
  | obj (o : Obj)

/-- The body of `iter_modules`' inner loop, `:117-120`, for importer `i` and one `(name,
ispkg)`, with `yielded`: a name already yielded is skipped; otherwise `ModuleInfo(i, name,
ispkg)` is yielded and the name recorded. -/
def imStep (k : σ → ModInfo → RM U σ) (i : Obj) (st : List String × σ) (np : NP) :
    RM U (List String × σ) :=
  if st.1.contains np.1 then pure st
  else do
    let acc ← k st.2 { finder := i, name := np.1, ispkg := np.2 }
    pure (st.1 ++ [np.1], acc)

/-- The body of `iter_modules`' outer loop for importer `i`, `:116-120`, with `yielded`. -/
def imBody (O : Ops U) (fuel : Nat) (pre : String) (k : σ → ModInfo → RM U σ)
    (st : List String × σ) (i : Obj) : RM U (List String × σ) :=
  iterImporterModules O fuel i pre (imStep k i) st

/-- `iter_modules(path, prefix)`, `Lib/pkgutil.py:97-120`, run with loop body `k`: `None` →
the importers of `iter_importers()`; a `str` → `ValueError`; otherwise `map(get_importer,
path)`. -/
def iterModules (O : Ops U) (fuel : Nat) (path : PathArg) (pre : String)
    (k : σ → ModInfo → RM U σ) (acc : σ) : RM U σ :=
  let body := imBody O fuel pre k
  match path with
  | .none => do
    let (_, acc) ← iterImporters O fuel "" body ([], acc)
    pure acc
  | .str _ => raise (mkE "ValueError" "path must be None or list of paths to look for modules in")
  | .list l => do
    let (_, acc) ← forSrc O (.list l) (fun st item => do
      let i ← getImporter O fuel item; body st i) fuel 0 ([], acc)
    pure acc
  | .obj o => do
    let (_, acc) ← forSrc O (.obj o) (fun st item => do
      let i ← getImporter O fuel item; body st i) fuel 0 ([], acc)
    pure acc

/-- `[p for p in path if not seen(p)]`, `:92`, from the `n`-th value of `src`: `seen` marks
each new item. -/
def unseen (O : Ops U) (src : Src) : Nat → Nat → List Obj → List Obj → RM U (List Obj × List Obj)
  | 0, _, _, _ => raise fuelE
  | f + 1, n, seen, out => do
    let x ← srcItem O src n
    match x with
    | none => pure (seen, out)
    | some p =>
      if seen.contains p then unseen O src f (n + 1) seen out
      else unseen O src f (n + 1) (seen ++ [p]) (out ++ [p])

/-- The `try: __import__(info.name)` of `:75-85`: `true` when the import succeeded; an
`ImportError` calls `onerror(info.name)` when given; another `Exception` calls it when given and
propagates otherwise; a `BaseException` propagates. -/
def walkImport (O : Ops U) (onerror : Obj) (name : String) : RM U Bool :=
  tryE (do O.import_ name; pure true) (fun e =>
    if e.isA "ImportError" then
      (if onerror = .none then pure false else do let _ ← O.call onerror [.str name]; pure false)
    else if e.isA "Exception" then
      (if onerror = .none then raise e else do let _ ← O.call onerror [.str name]; pure false)
    else raise e)

/-- The body of `walk_packages`' loop for one `info`, `:71-94`, with this call's `seen` items
and the recursive call `rec` (`yield from walk_packages(path, info.name + '.', onerror)`): the
`yield`, then for a package the import, `getattr(sys.modules[info.name], '__path__', None) or
[]`, the unseen items, and the recursion. -/
def walkStep (O : Ops U) (fuel : Nat) (onerror : Obj) (k : σ → ModInfo → RM U σ)
    (rec : List Obj → String → σ → RM U σ) (st : List Obj × σ) (info : ModInfo) :
    RM U (List Obj × σ) := do
  let acc ← k st.2 info
  let ispkg ← truthyM O info.ispkg
  if !ispkg then pure (st.1, acc)
  else do
    let r ← walkImport O onerror info.name
    if !r then pure (st.1, acc)
    else do
      let m ← modItem info.name
      let p ← getattrD O m "__path__" .none
      let t ← truthyM O p
      let (seen, l) ← if t then unseen O (.obj p) fuel 0 st.1 [] else pure (st.1, [])
      let acc ← rec l (info.name ++ ".") acc
      pure (seen, acc)

/-- `walk_packages(path, prefix, onerror)`, `Lib/pkgutil.py:40-94`, run with loop body `k`.
`seen` is local to each call: the nested `def seen(p, m={})` is executed, and its default `{}`
evaluated, each time `walk_packages` runs, so the recursive call starts with an empty one. For
each `info` of `iter_modules(path, prefix)`, `walkStep`. `depth` bounds the recursion. -/
def walk (O : Ops U) (fuel : Nat) (onerror : Obj) (k : σ → ModInfo → RM U σ) :
    Nat → PathArg → String → σ → RM U σ
  | 0, _, _, _ => raise fuelE
  | depth + 1, path, pre, acc => do
    let (_, acc) ← iterModules O fuel path pre
      (walkStep O fuel onerror k (fun l pre acc => walk O fuel onerror k depth (.list l) pre acc))
      ([], acc)
    pure acc

/-! ### `get_data` -/

/-- `os.path.dirname` of an object: a `str`, or the `TypeError` of `os.fspath`. -/
def dirnameM (o : Obj) : RM U String :=
  match o with
  | .str p => pure (dirname p)
  | o => raise (mkE "TypeError" s!"expected str, bytes or os.PathLike object, not {NameCut.cut200 (NameCut.short o.tpName)}")

/-- `get_data(package, resource)`, `Lib/pkgutil.py:361-401`. -/
def getData (O : Ops U) (package resource : String) : RM U Obj := do
  let spec ← O.findSpec package
  if spec = .none then pure .none
  else do
    let loader ← O.getAttr spec "loader"
    if loader = .none then pure .none
    else do
      let h ← hasattrM O loader "get_data"
      if !h then pure .none
      else do
        let g ← modGet package
        let mod ← match g with
          | some v => do
            let t ← truthyM O v
            if t then pure v else O.bootLoad spec
          | none => O.bootLoad spec
        if mod = .none then pure .none
        else do
          let hf ← hasattrM O mod "__file__"
          if !hf then pure .none
          else do
            let parts := splitStr '/' resource
            let f ← O.getAttr mod "__file__"
            let d ← dirnameM f
            callM O loader "get_data" [.str (joinAll d parts)]

/-! ### `extend_path` -/

/-- The result of `extend_path`: the argument itself (not a list), or a new list. -/
inductive PathRet where
  | same (o : Obj)
  | list (l : List Obj)
  deriving Repr, DecidableEq

/-- `for portion in portions: if portion not in path: path.append(portion)`, `:335-339`. -/
def addPortions (O : Ops U) (fuel : Nat) (portions : Option Obj) (path : List Obj) :
    RM U (List Obj) :=
  match portions with
  | none => pure path
  | some o => forSrc O (.obj o) (fun p x => pure (if p.contains x then p else p ++ [x])) fuel 0 path

/-- The lines of an open `.pkg` file, `:351-356`: `rstrip('\n')`, blank and `#` lines skipped,
the rest appended. -/
def pkgLines (O : Ops U) (fuel : Nat) (f : Obj) (path : List Obj) : RM U (List Obj) :=
  forSrc O (.obj f) (fun p line =>
    match line with
    | .str l =>
      let l := rstripC '\n' l
      pure (if l.isEmpty || startsWith l "#" then p else p ++ [.str l])
    | _ => raise (scopeE "a line not a str")) fuel 0 path

/-- `:325-339` for a `str` `dir`: `get_importer(dir)`; for a finder, the portions of
`find_spec(final_name).submodule_search_locations` (when `find_spec` exists) or of
`find_loader(final_name)` (when only that exists), each appended when not in `path`. -/
def extendPortions (O : Ops U) (fuel : Nat) (final : String) (path : List Obj) (d : String) :
    RM U (List Obj) := do
  let finder ← getImporter O fuel (.str d)
  if finder = .none then pure path else do
    let hs ← hasattrM O finder "find_spec"
    let portions ← if hs then do
        let spec ← callM O finder "find_spec" [.str final]
        if spec = .none then pure none else do
          let ssl ← O.getAttr spec "submodule_search_locations"
          let t ← truthyM O ssl
          pure (if t then some ssl else none)
      else do
        let hl ← hasattrM O finder "find_loader"
        if hl then do
          let r ← callM O finder "find_loader" [.str final]
          let (_, p) ← O.unpack2 r
          pure (some p)
        else pure none
    addPortions O fuel portions path

/-- `:341-356` for a `str` `dir`: the `<name>.pkg` file in `dir`, when `os.path.isfile`: an
`OSError` of `open` is reported on `sys.stderr`; otherwise its lines are appended and the file
closed. -/
def extendPkgFile (O : Ops U) (fuel : Nat) (sname : String) (path : List Obj) (d : String) :
    RM U (List Obj) := do
  let pkgfile := joinAll d [sname]
  let isf ← O.isfile pkgfile
  if !isf then pure path
  else do
    let fo ← tryE (do let f ← O.openText pkgfile; pure (some f)) (fun e =>
      if e.isA "OSError" then do
        writeErr s!"Can't open {pkgfile}: {e.msg}\n"
        pure none
      else raise e)
    match fo with
    | none => pure path
    | some f => finallyE (pkgLines O fuel f path) (O.close f)

/-- One `dir` of the search path, `:320-356`: a non-`str` is skipped. -/
def extendDir (O : Ops U) (fuel : Nat) (sname final : String) (path : List Obj) (dir : Obj) :
    RM U (List Obj) :=
  match dir with
  | .str d => do
    let path ← extendPortions O fuel final path d
    extendPkgFile O fuel sname path d
  | _ => pure path

/-- `extend_path(path, name)`, `Lib/pkgutil.py:267-358`: a non-list `path` is returned as is;
otherwise a copy, extended for each `str` directory of `sys.modules[parent].__path__` (a
`KeyError` or `AttributeError` there returns the copy) or `sys.path`. -/
def extendPath (O : Ops U) (fuel : Nat) (path : PathArg) (name : String) : RM U PathRet :=
  match path with
  | .list l => do
    let sname := name ++ ".pkg"
    let parent := rpartition0 name
    let final := rpartition2 name
    let src ← if parent.isEmpty then pure (some Src.sysPath) else
      tryE (do let m ← modItem parent; let p ← O.getAttr m "__path__"; pure (some (Src.obj p)))
        (fun e => if e.isA "KeyError" || e.isA "AttributeError" then pure none else raise e)
    match src with
    | none => pure (.list l)
    | some src => do
      let r ← forSrc O src (extendDir O fuel sname final) fuel 0 l
      pure (.list r)
  | .none => pure (.same .none)
  | .str s => pure (.same (.str s))
  | .obj o => pure (.same o)

end PyLean.ImportSys.Run
