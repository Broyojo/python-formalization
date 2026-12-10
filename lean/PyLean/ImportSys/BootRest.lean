import PyLean.ImportSys.SpecMore
import PyLean.ImportSys.Locks

/-!
The rest of `Lib/importlib/_bootstrap.py` (CPython 3.15.2): `_wrap`, `_call_with_frames_removed`,
`_spec_from_module`, `_load`, `BuiltinImporter.exec_module`, `FrozenImporter._fix_up_module`,
`find_spec` and `exec_module`, and `_handle_fromlist`, over arbitrary objects (`Ops`, as in
`ImportSys/Spec.lean`) and a state `S` that callbacks may change and that an exception does not
roll back.

The `_imp` functions these call (`find_frozen`, `get_frozen_object`, `is_frozen_package`,
`exec_builtin`) are parameters: the frozen-module table is abstract. They are looked up on the
module global `_imp` at call time, so the difftest replaces `_imp` by a stand-in with the same
signatures; each parameter's docstring states what is assumed of it.
-/

namespace PyLean.ImportSys.Spec

open PyLean.ImportSys

/-! ### Code with state: `S → S × PyE β`, an exception keeps the state reached -/

/-- A computation on state `S` that may raise; changes made before an exception stay. -/
def SE (S β : Type) : Type := S → S × PyE β

instance {S : Type} : Monad (SE S) where
  pure a s := (s, .ok a)
  bind x f s :=
    match x s with
    | (s1, .ok a) => f a s1
    | (s1, .error e) => (s1, .error e)

def SE.lift {S β : Type} (x : PyE β) : SE S β := fun s => (s, x)
def SE.raise {S β : Type} (e : Exc) : SE S β := fun s => (s, .error e)

@[simp] theorem SE.pure_apply {S β : Type} (a : β) (s : S) : (pure a : SE S β) s = (s, .ok a) := rfl
@[simp] theorem SE.bind_apply {S β γ : Type} (x : SE S β) (f : β → SE S γ) (s : S) :
    (x >>= f) s = (match x s with
      | (s1, .ok a) => f a s1
      | (s1, .error e) => (s1, .error e)) := rfl
@[simp] theorem SE.lift_apply {S β : Type} (x : PyE β) (s : S) : (SE.lift x : SE S β) s = (s, x) := rfl
@[simp] theorem SE.raise_apply {S β : Type} (e : Exc) (s : S) :
    (SE.raise e : SE S β) s = (s, .error e) := rfl

/-- `_call_with_frames_removed(f, *args, **kwds)`, `Lib/importlib/_bootstrap.py:483-491`:
`return f(*args, **kwds)`, the arguments passed as given, `f`'s value returned and its exception
propagated unchanged. (Its other effect, `remove_importlib_frames` in `Python/import.c` cutting
the importlib frames that end in this call out of a traceback, is outside the model: there are
no tracebacks.) -/
def callWFR {β γ : Type} (f : β → γ) (args : β) : γ := f args

section
variable {S α : Type} (O : Ops α)

/-! ### `_wrap`, `:40-45` -/

/-- The object `new` of `_wrap(new, old)`, which lives in the state: `setattr(new, k, v)`, the
read `new.__dict__`, and a call `u(x)` of a bound method (all fallible). -/
structure WrapOps (S α : Type) where
  setattr : String → α → SE S Unit
  newDict : S → PyE α
  call : α → α → SE S Unit

/-- `['__module__', '__name__', '__qualname__', '__doc__']`, `:42`. -/
def wrapKeys : List String := ["__module__", "__name__", "__qualname__", "__doc__"]

/-- The loop of `:42-44`: `if hasattr(old, k): setattr(new, k, getattr(old, k))`. -/
def wrapLoop (W : WrapOps S α) (old : α) : List String → SE S Unit
  | [] => pure ()
  | k :: ks => fun s =>
    match hasattrO O old k with
    | .error e => (s, .error e)
    | .ok false => wrapLoop W old ks s
    | .ok true =>
      match O.getattr old k with
      | .error e => (s, .error e)
      | .ok v =>
        match W.setattr k v s with
        | (s1, .error e) => (s1, .error e)
        | (s1, .ok ()) => wrapLoop W old ks s1

/-- `_wrap(new, old)`, `:40-45`: the loop, then `new.__dict__.update(old.__dict__)`: read
`new.__dict__`, look up its `update`, read `old.__dict__`, call. Returns `None`. -/
def wrapG (W : WrapOps S α) (old : α) : SE S α := fun s =>
  match wrapLoop O W old wrapKeys s with
  | (s1, .error e) => (s1, .error e)
  | (s1, .ok ()) =>
    match W.newDict s1 with
    | .error e => (s1, .error e)
    | .ok d =>
      match O.getattr d "update" with
      | .error e => (s1, .error e)
      | .ok u =>
        match O.getattr old "__dict__" with
        | .error e => (s1, .error e)
        | .ok od =>
          match W.call u od s1 with
          | (s2, .error e) => (s2, .error e)
          | (s2, .ok ()) => (s2, .ok O.none)

/-! ### `BuiltinImporter.exec_module`, `:918-921`, and `FrozenImporter.exec_module`, `:1090-1095` -/

/-- `BuiltinImporter.exec_module(module)`, `:918-921`:
`_call_with_frames_removed(_imp.exec_builtin, module)`, whose value is dropped: `None`.
`execBuiltin` is `_imp.exec_builtin` (any fallible callback). -/
def builtinExecModule (execBuiltin : α → SE S α) (module : α) : SE S α := fun s =>
  match callWFR execBuiltin module s with
  | (s1, .error e) => (s1, .error e)
  | (s1, .ok _) => (s1, .ok O.none)

/-- `FrozenImporter.exec_module(module)`, `:1090-1095`: `spec = module.__spec__`,
`name = spec.name`, `code = _call_with_frames_removed(_imp.get_frozen_object, name)`, then
`exec(code, module.__dict__)` (`module.__dict__` read after the code is fetched). `getFrozen` is
`_imp.get_frozen_object` (any fallible callback; the real one rejects a non-`str` with
`TypeError`), `execCode code d` is `exec(code, d)` (it runs the module code, so anything may
happen). Returns `None`. -/
def frozenExecModule (getFrozen : α → SE S α) (execCode : α → α → SE S Unit) (module : α) :
    SE S α := fun s =>
  match O.getattr module "__spec__" with
  | .error e => (s, .error e)
  | .ok spec =>
    match O.getattr spec "name" with
    | .error e => (s, .error e)
    | .ok name =>
      match callWFR getFrozen name s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok code) =>
        match O.getattr module "__dict__" with
        | .error e => (s1, .error e)
        | .ok d =>
          match execCode code d s1 with
          | (s2, .error e) => (s2, .error e)
          | (s2, .ok ()) => (s2, .ok O.none)

/-! ### `FrozenImporter.find_spec`, `:1047-1075` -/

/-- What `FrozenImporter.find_spec` returns: `None` or the spec `spec_from_loader` made (a
`ModuleSpec`, or the object `spec_from_file_location` returned), updated. -/
abbrev FrozenSpec (α : Type) := Option (SpecOut α)

/-- The parameters of `FrozenImporter.find_spec` besides `spec_from_loader`'s:
* `findFrozen s`: `_imp.find_frozen(s)` for a `str` `s` (the frozen-module table, abstract):
  `None`, or `(data, ispkg, origname)` with `ispkg` a bool and `origname` a `str` or `None`
  (`Python/import.c:5193-5232`); it may raise (`ImportError` for an excluded or invalid entry);
* `resolve origname fullname ispkg`: `cls._resolve_filename(origname, fullname, ispkg)` and the
  unpacking into `(filename, pkgdir)` (a subclass may override it; `FrozenImporter`'s own is
  `resolveFilename`, which caches `_SEP`, so it may change the state);
* `mkState filename origname`: `type(sys.implementation)(filename=..., origname=...)`;
* `setLS`, `insertPkg`: `v.loader_state = x` and `v.submodule_search_locations.insert(0, p)` on
  an object `v` that `spec_from_file_location` returned (only reached for a `cls` with a false
  `_ORIGIN` and a `get_filename`). -/
structure FrozenFindOps (S α : Type) where
  findFrozen : String → SE S (Option (Bool × Option String))
  resolve : α → α → Bool → SE S (α × α)
  mkState : α → α → α
  setLS : α → α → SE S Unit
  insertPkg : α → α → SE S Unit

/-- `FrozenImporter.find_spec(fullname)`, `:1047-1075`, for a class `cls` (`FrozenImporter` or a
subclass). `_imp.find_frozen` takes `str` only (Argument Clinic `unicode` converter,
`Python/clinic/import.c.h`): `TypeError('find_frozen() argument 1 must be str, not T')`. Then
`spec_from_loader(fullname, cls, origin=cls._ORIGIN, is_package=ispkg)` (`specFromLoader`, with
`cls._ORIGIN` read first), `cls._resolve_filename(origname, fullname, ispkg)`,
`spec.loader_state = ...`, and `if pkgdir: spec.submodule_search_locations.insert(0, pkgdir)`. -/
def frozenFindSpec (bootExt : Bool) (sffl : α → α → Option Bool → PyE α)
    (isPkgCall : α → α → PyR α α) (F : FrozenFindOps S α) (cls fullname : α) :
    S → S × PyR α (FrozenSpec α) := fun s =>
  match O.asStr fullname with
  | none =>
    (s, .error (.exc (.typeError
      s!"find_frozen() argument 1 must be str, not {clinicTp O fullname}")))
  | some fs =>
    match callWFR F.findFrozen fs s with
    | (s1, .error e) => (s1, .error (.exc e))
    | (s1, .ok none) => (s1, .ok none)
    | (s1, .ok (some (ispkg, orig))) =>
      match O.getattr cls "_ORIGIN" with
      | .error e => (s1, .error (.exc e))
      | .ok o =>
        match specFromLoader O bootExt sffl isPkgCall fullname cls o (O.ofBool ispkg) with
        | .error r => (s1, .error r)
        | .ok sp =>
          let orn := match orig with | some t => O.ofStr t | none => O.none
          match F.resolve orn fullname ispkg s1 with
          | (s2, .error e) => (s2, .error (.exc e))
          | (s2, .ok (filename, pkgdir)) =>
            let ls := F.mkState filename orn
            match sp with
            | .spec r =>
              let r := { r with loaderState := ls }
              match O.truthy pkgdir with
              | .error e => (s2, .error (.exc e))
              | .ok false => (s2, .ok (some (.spec r)))
              | .ok true =>
                match r.smsl with
                | .list xs => (s2, .ok (some (.spec { r with smsl := .list (pkgdir :: xs) })))
                | .none => (s2, .error (.exc (attrErr "NoneType" "insert")))
                | .other x => (s2, .error (.exc (attrErr (O.tpName x) "insert")))
            | .file v =>
              match F.setLS v ls s2 with
              | (s3, .error e) => (s3, .error (.exc e))
              | (s3, .ok ()) =>
                match O.truthy pkgdir with
                | .error e => (s3, .error (.exc e))
                | .ok false => (s3, .ok (some (.file v)))
                | .ok true =>
                  match F.insertPkg v pkgdir s3 with
                  | (s4, .error e) => (s4, .error (.exc e))
                  | (s4, .ok ()) => (s4, .ok (some (.file v)))

/-! ### `_spec_from_module`, `:675-710` -/

/-- What `_spec_from_module` returns: the module's own `__spec__`, or a new `ModuleSpec` `s`
whose `_set_fileattr` is the object `fa` (the raw result of `origin == location`, or `False`),
not `s.setFileattr`; `has_location` returns `fa` as is. -/
inductive SfmOut (α : Type) where
  | existing (spec : α)
  | built (s : ModuleSpec α) (fa : α)

/-- `:685-710`, after `__spec__` was missing or `None`. `listOf p` is `list(p)` (fallible:
`TypeError` for a non-iterable, or whatever iteration raises); `eq a b` is `a == b` (any object,
fallible). -/
def sfmBuild (listOf : α → PyE (List α)) (eq : α → α → PyE α) (module loader origin : α) :
    PyE (SfmOut α) := do
  -- :685
  let name ← O.getattr module "__name__"
  -- :686-691
  let loader ← if O.isNone loader then do
      match ← getattrOpt O module "__loader__" with
      | some l => pure l
      | none => pure loader
    else pure loader
  -- :692-695
  let location := (← getattrOpt O module "__file__").getD O.none
  -- :696-700
  let origin ← if O.isNone origin then do
      let origin ← if !O.isNone loader then getattrD O loader "_ORIGIN" else pure origin
      if !(← O.truthy origin) && !O.isNone location then pure location else pure origin
    else pure origin
  -- :701-704: the AttributeError of the read or of list() itself
  let smsl ← match (do let p ← O.getattr module "__path__"; listOf p) with
    | .ok xs => pure (some xs)
    | .error e => if e.cls = "AttributeError" then pure none else throw e
  -- :706-710
  let s ← specInit O "ModuleSpec" name loader origin O.none O.none
  let fa ← if O.isNone location then pure (O.ofBool false) else eq origin location
  let sm : Smsl α := match smsl with | some xs => .list xs | none => .none
  pure (.built { s with cached := O.none, smsl := sm } fa)

/-- `_spec_from_module(module, loader=None, origin=None)`, `:675-710`: `module.__spec__` when it
is there and not `None` (another exception of the read propagates), else a new spec. -/
def specFromModule (listOf : α → PyE (List α)) (eq : α → α → PyE α) (module loader origin : α) :
    PyE (SfmOut α) :=
  match getattrOpt O module "__spec__" with
  | .error e => .error e
  | .ok (some spec) =>
    if O.isNone spec then sfmBuild O listOf eq module loader origin else .ok (.existing spec)
  | .ok none => sfmBuild O listOf eq module loader origin

/-! ### `_handle_fromlist`, `:1392-1426` -/

/-- What `_handle_fromlist` touches, on a state `S`: the module's attributes as they are now
(`getM`; an import may bind new ones), iteration (`iter`, `next`: `next` gives `none` at the
end; both fallible and may change the state, so a from-list may be any iterable, even one an
import changes), `module.__name__ + '.__all__'` (`plus`, then formatted), `type(x).__name__`,
`sys.modules.get(name, _NEEDS_LOADING)` (`smGet`, `none` when absent) and `import_` (`imp`). -/
structure FlOps (S α ι : Type) where
  getM : S → String → PyE α
  iter : α → SE S ι
  next : ι → SE S (Option α)
  plus : α → String → PyE String
  typeName : α → String
  smGet : S → String → PyE (Option α)
  imp : String → SE S α

variable {ι : Type}

/-- `module.k` now. -/
def getMS (F : FlOps S α ι) (k : String) : SE S α := fun s => (s, F.getM s k)

/-- `hasattr(module, k)` now: an `AttributeError` is `False`, another exception propagates. -/
def hasattrMS (F : FlOps S α ι) (k : String) : SE S Bool := fun s =>
  (s, match F.getM s k with
    | .ok _ => .ok true
    | .error e => if e.cls = "AttributeError" then .ok false else .error e)

/-- `except ModuleNotFoundError as exc: if (exc.name == from_name and
sys.modules.get(from_name, _NEEDS_LOADING) is not None): continue; raise`, `:1418-1425`.
(`ModuleNotFoundError` has no built-in subclass; a user subclass, and a non-`str` `exc.name`, are
out of scope: `Exc.name` is an `Option String`.) -/
def hflHandler (F : FlOps S α ι) (fromName : String) (e : Exc) : SE S Unit := fun s =>
  if e.cls = "ModuleNotFoundError" ∧ e.name = some fromName then
    match F.smGet s fromName with
    | .error e2 => (s, .error e2)
    | .ok v =>
      if (match v with | none => true | some v => !O.isNone v) then (s, .ok ())
      else (s, .error e)
  else (s, .error e)

/-- `_call_with_frames_removed(import_, from_name)` with the handler, `:1416-1425`. -/
def hflImport (F : FlOps S α ι) (fromName : String) : SE S Unit := fun s =>
  match callWFR F.imp fromName s with
  | (s1, .ok _) => (s1, .ok ())
  | (s1, .error e) => hflHandler O F fromName e s1

/-- The body of the loop for one item `x`, `:1403-1425`; `star` is the recursive call of
`:1412-1413`. -/
def hflItem (F : FlOps S α ι) (rc : Bool) (star : SE S Unit) (x : α) : SE S Unit :=
  match O.asStr x with
  | none =>
    -- :1403-1409
    if rc then do
      let n ← getMS F "__name__"
      let w ← SE.lift (F.plus n ".__all__")
      SE.raise (.typeError s!"Item in {w} must be str, not {F.typeName x}")
    else SE.raise (.typeError s!"Item in ``from list'' must be str, not {F.typeName x}")
  | some t =>
    if t = "*" then
      -- :1410-1413
      if rc then pure () else do
        if ← hasattrMS F "__all__" then star else pure ()
    else do
      -- :1414-1425
      if ← hasattrMS F t then pure () else do
        let n ← getMS F "__name__"
        let nf ← SE.lift (O.fmt n)
        hflImport O F (nf ++ "." ++ t)

/-- `for x in <iterator>: ...`, with fuel. -/
def hflLoop (F : FlOps S α ι) (rc : Bool) (star : SE S Unit) : Nat → ι → SE S Unit
  | 0, _ => SE.raise Exc.fuel
  | n + 1, it => do
    match ← F.next it with
    | none => pure ()
    | some x => do
      hflItem O F rc star x
      hflLoop F rc star n it

/-- `_handle_fromlist(module, module.__all__, import_, recursive=True)`, `:1412-1413`: `__all__`
read again, iterated; the result is dropped. -/
def hflStar (F : FlOps S α ι) (fuel : Nat) : SE S Unit := do
  let all ← getMS F "__all__"
  let it ← F.iter all
  hflLoop O F true (pure ()) fuel it

/-- `_handle_fromlist(module, fromlist, import_, *, recursive)`, `:1392-1426`. -/
def handleFromlistG (F : FlOps S α ι) (fuel : Nat) (module fromlist : α) (rc : Bool) :
    SE S α := do
  let it ← F.iter fromlist
  hflLoop O F rc (hflStar O F fuel) fuel it
  pure module

/-! ### `FrozenImporter._fix_up_module`, `:953-1020` -/

/-- What `_fix_up_module` touches, on a state `S`: the module's attributes (`getM`, `setM`),
`vars(module).pop('__origname__', None)` (`popOrig`; `vars()` of an object without `__dict__`
raises `TypeError`), attribute reads and the `loader_state` store on the spec and its
`loader_state` (`getA`, `setA`), `lst.insert(0, x)` and `lst.extend(x)` on the search-location
list, `bool(a == b)` and `bool(a != b)` (`eqB`, `neB`), `sorted(vars(state)) == ['filename',
'origname']` (`varsOk`), `_imp.is_frozen_package(name)` (`isFrozenPkg`, the abstract frozen
table: a bool, or an exception such as `ImportError` for a name that is not frozen), and
`cls._resolve_filename(origname, name, ispkg)` unpacked (`resolve`); `mkState` and `mkList` build
the `SimpleNamespace` and a new list. Every one is fallible and may change the state. -/
structure FixOps (S α : Type) where
  getM : S → String → PyE α
  setM : String → α → SE S Unit
  popOrig : SE S α
  getA : S → α → String → PyE α
  setA : α → String → α → SE S Unit
  insert0 : α → α → SE S Unit
  extend : α → α → SE S Unit
  eqB : α → α → SE S Bool
  neB : α → α → SE S Bool
  varsOk : α → SE S Bool
  isFrozenPkg : α → SE S Bool
  resolve : α → α → Bool → SE S (α × α)
  mkState : α → α → α
  mkList : List α → α

/-- `raise AssertionError(msg)`; `str()` of it is `msg` (a `~` message is a formatted object). -/
def assertErr (msg : String) : Exc := { cls := "AssertionError", msg }

def fGetM (F : FixOps S α) (k : String) : SE S α := fun s => (s, F.getM s k)
def fGetA (F : FixOps S α) (x : α) (k : String) : SE S α := fun s => (s, F.getA s x k)
def fHasM (F : FixOps S α) (k : String) : SE S Bool := fun s =>
  (s, match F.getM s k with
    | .ok _ => .ok true
    | .error e => if e.cls = "AttributeError" then .ok false else .error e)
def fTruthy (x : α) : SE S Bool := SE.lift (O.truthy x)

/-- `assert not hasattr(module, k), module.k`: on failure the message reads `module.k` again. -/
def fAssertNoAttr (F : FixOps S α) (k : String) : SE S Unit := do
  if ← fHasM F k then do
    let _ ← fGetM F k
    SE.raise (assertErr "~module attribute")
  else pure ()

/-- `try: module.k = v except AttributeError: pass`. -/
def fSetSwallow (F : FixOps S α) (k : String) (v : α) : SE S Unit := fun s =>
  match F.setM k v s with
  | (s1, .error e) => if e.cls = "AttributeError" then (s1, .ok ()) else (s1, .error e)
  | r => r

/-- `:970-976` of the `state is None` branch: the spec's search locations checked against
`ispkg`, `pkgdir` inserted at their front when true. -/
def fxSpecPath (F : FixOps S α) (spec : α) (ispkg : Bool) (path pkgdir : α) : SE S Unit := do
  if ispkg then do
    if !(← F.eqB path (F.mkList [])) then SE.raise (assertErr "~__path__")
    if ← fTruthy O pkgdir then do
      let p2 ← fGetA F spec "submodule_search_locations"
      F.insert0 p2 pkgdir
  else
    if !O.isNone path then SE.raise (assertErr "~__path__")

/-- `:979-984`: `assert not hasattr(module, '__file__')`, then `module.__file__ = filename`
when true, `AttributeError` passed over. -/
def fxFile (F : FixOps S α) (filename : α) : SE S Unit := do
  fAssertNoAttr F "__file__"
  if ← fTruthy O filename then fSetSwallow F "__file__" filename

/-- `:985-988`: a package's `module.__path__` made the spec's list. -/
def fxModPath (F : FixOps S α) (ispkg : Bool) (path : α) : SE S Unit := do
  if ispkg then do
    let mp ← fGetM F "__path__"
    if ← F.neB mp path then do
      let mp2 ← fGetM F "__path__"
      if !(← F.eqB mp2 (F.mkList [])) then do
        let _ ← fGetM F "__path__"
        SE.raise (assertErr "~module.__path__")
      let mp3 ← fGetM F "__path__"
      F.extend mp3 path

/-- The `state is None` branch, `:961-988`. -/
def fixUpFresh (F : FixOps S α) (spec : α) : SE S Unit := do
  -- :961-962
  let origname ← F.popOrig
  if !(← fTruthy O origname) then SE.raise (assertErr "see PyImport_ImportFrozenModuleObject()")
  -- :963-964
  let ispkg ← fHasM F "__path__"
  let name ← fGetM F "__name__"
  let fp ← F.isFrozenPkg name
  if fp != ispkg then SE.raise (assertErr (if ispkg then "True" else "False"))
  -- :965-969
  let sname ← fGetA F spec "name"
  let (filename, pkgdir) ← F.resolve origname sname ispkg
  F.setA spec "loader_state" (F.mkState filename origname)
  -- :970-976
  let path ← fGetA F spec "submodule_search_locations"
  fxSpecPath O F spec ispkg path pkgdir
  -- :979-984
  fxFile O F filename
  -- :985-988
  fxModPath F ispkg path

/-- `assert c, msg`, with `msg` read only on failure. -/
def fAssert (c : SE S Bool) (msg : SE S Unit) : SE S Unit := do
  if ← c then pure () else do
    msg
    SE.raise (assertErr "~")

/-- `:996-1008` of the `else` branch (`ispkg` is `path is not None`): the loader state checked;
the expected `__file__`. -/
def ckState (F : FixOps S α) (spec state path : α) : SE S α := do
  let ispkg := !O.isNone path
  let pathDflt := if ispkg then F.mkList [] else O.none
  let orn ← fGetA F state "origname"
  if ← fTruthy O orn then do
    let sname ← fGetA F spec "name"
    let (file, pkgdir) ← F.resolve orn sname ispkg
    fAssert (do F.eqB (← fGetA F state "filename") file)
      (do let _ ← fGetA F state "filename"; pure ())
    if ← fTruthy O pkgdir then fAssert (F.eqB path (F.mkList [pkgdir])) (pure ())
    else fAssert (F.eqB path pathDflt) (pure ())
    pure file
  else do
    fAssert (do pure (O.isNone (← fGetA F state "filename")))
      (do let _ ← fGetA F state "filename"; pure ())
    fAssert (F.eqB path pathDflt) (pure ())
    pure O.none

/-- `:1010-1014`: the module's `__file__` checked against the expected one. -/
def ckFile (F : FixOps S α) (file : α) : SE S Unit := do
  if ← fTruthy O file then do
    if !(← fHasM F "__file__") then SE.raise (assertErr "")
    fAssert (do F.eqB (← fGetM F "__file__") file) (do let _ ← fGetM F "__file__"; pure ())
  else fAssertNoAttr F "__file__"

/-- `:1015-1019`: the module's `__path__` checked against the spec's. -/
def ckPath (F : FixOps S α) (ispkg : Bool) (path : α) : SE S Unit := do
  if ispkg then do
    if !(← fHasM F "__path__") then SE.raise (assertErr "")
    fAssert (do F.eqB (← fGetM F "__path__") path) (do let _ ← fGetM F "__path__"; pure ())
  else fAssertNoAttr F "__path__"

/-- The `else` branch, `:990-1019`: checks only. -/
def fixUpCheck (F : FixOps S α) (spec state : α) : SE S Unit := do
  -- :992-995
  let path ← fGetA F spec "submodule_search_locations"
  let ispkg := !O.isNone path
  fAssert (F.varsOk state) (pure ())
  -- :996-1008
  let file ← ckState O F spec state path
  -- :1010-1014
  ckFile O F file
  -- :1015-1019
  ckPath F ispkg path

/-- `assert not spec.has_location`, `:1020`, and the `None` returned. -/
def fixUpTail (F : FixOps S α) (spec : α) : SE S α := do
  if ← fTruthy O (← fGetA F spec "has_location") then SE.raise (assertErr "")
  pure O.none

/-- `FrozenImporter._fix_up_module(module)`, `:953-1020`. Returns `None`. (`module` is reached
through `F`.) -/
def fixUpModule (F : FixOps S α) : SE S α := do
  -- :955-956
  let spec ← fGetM F "__spec__"
  let state ← fGetA F spec "loader_state"
  if O.isNone state then fixUpFresh O F spec else fixUpCheck O F spec state
  fixUpTail O F spec

end

/-! ### `_load`, `:877-887` -/

/-- `_load(spec)`, `:877-887`: `with _ModuleLockManager(spec.name): return _load_unlocked(spec)`.
`specName` is the read `spec.name`; `key name` the lookup of `name` in `_module_locks`
(`_get_module_lock`, `:429-463`; it raises `TypeError` for an unhashable name, inside the import
lock that its `finally` releases, so nothing changes), naming the lock; names are compared as
their keys. `body` is `_load_unlocked(spec)` (`ImportSys/Load.lean`), any lock-model computation.
The lock itself is `Locks.withModuleLock` (`ImportSys/Locks.lean`). -/
def loadG {α β : Type} (specName : PyE α) (key : α → PyE String) (body : Locks.LM β) :
    Locks.LM β :=
  match specName with
  | .error e => Locks.throwL e
  | .ok n =>
    match key n with
    | .error e => Locks.throwL e
    | .ok k => Locks.withModuleLock k body

end PyLean.ImportSys.Spec
