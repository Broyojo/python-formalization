import PyLean.CoreLibs.Functools.Dispatch

/-!
`update_wrapper`, `wraps`, `cached_property`, `singledispatchmethod`, the deprecation wrapper of `reduce`, and
the decorator layer of `lru_cache`: Lib/functools.py:32-77, 555-602, 747-749, 1016-1128, 1137-1178,
1182-1196.
-/

namespace PyLean.CoreLibs.Functools

open PyLean

/-- An object as its attributes. -/
abbrev Attrs (α : Type) := List (String × α)

/-- `d[k] = v`: an existing key keeps its position. -/
def setAttr {α : Type} (o : Attrs α) (k : String) (v : α) : Attrs α :=
  if o.any (fun p => p.1 == k) then o.map (fun p => if p.1 == k then (k, v) else p) else o ++ [(k, v)]

/-- `dict.update`. -/
def dictUpdate {α : Type} (d e : Attrs α) : Attrs α := e.foldl (fun acc p => setAttr acc p.1 p.2) d

/-- The object written to. Its attributes live in `dict`, so `__dict__` and `setattr` see the same table, unless `hasDict`
is false, as with `__slots__`, or the name is one of `descr`, data descriptors of the type, as the six names of
`WRAPPER_ASSIGNMENTS` are on a function: `setattr` then goes to `slots`, and `__dict__` does not see it. `setFail` is an
exception from `setattr`, for a read-only attribute, `others` holds any other dict-valued attribute `updated` may
name, and `readFail` an exception from reading one. -/
structure Wrapper (α : Type) where
  dict : Attrs α
  hasDict : Bool := true
  slots : Attrs α := []
  setFail : String → Option PyExc := fun _ => none
  others : Attrs (Attrs α) := []
  descr : List String := []
  readFail : String → Option PyExc := fun _ => none

/-- `getattr(wrapper, k)`, after `update_wrapper`: a data descriptor goes before `__dict__`. -/
def Wrapper.get {α : Type} (w : Wrapper α) (k : String) : Option α :=
  if w.descr.contains k || !w.hasDict then w.slots.lookup k else w.dict.lookup k

/-- The object read from. `read` is `getattr`: `none` is `AttributeError`, and any other exception is one.
`dictOf` is `getattr(wrapped, attr, {})`, with the `{}` default written `none`. -/
structure Wrapped (α : Type) where
  read : String → Py (Option α)
  dictOf : String → Py (Option (Attrs α))

def wrapperSet {α : Type} (w : Wrapper α) (k : String) (v : α) : Py (Wrapper α) :=
  match w.setFail k with
  | some e => .error e
  | none =>
    if w.hasDict && !w.descr.contains k then .ok { w with dict := setAttr w.dict k v }
    else .ok { w with slots := setAttr w.slots k v }

/-- The first loop of `update_wrapper`, Lib/functools.py:50-56. -/
def assignLoop {α : Type} (wrapped : Wrapped α) : List String → Wrapper α → Py (Wrapper α)
  | [], w => .ok w
  | a :: rest, w =>
    match wrapped.read a with
    | .error e => .error e
    | .ok none => assignLoop wrapped rest w
    | .ok (some v) =>
      match wrapperSet w a v with
      | .error e => .error e
      | .ok w => assignLoop wrapped rest w

/-- The second loop, Lib/functools.py:57-58: `getattr(wrapper, attr).update(getattr(wrapped, attr, {}))`. The
target is read first, so a missing one raises before `wrapped` is read. -/
def updateLoop {α : Type} (wrapped : Wrapped α) : List String → Wrapper α → Py (Wrapper α)
  | [], w => .ok w
  | a :: rest, w =>
    match w.readFail a with
    | some e => .error e
    | none =>
    let target : Option (Attrs α) :=
      if a == "__dict__" then (if w.hasDict then some w.dict else none) else w.others.lookup a
    match target with
    | none => .error (.named "AttributeError" "~object has no attribute")
    | some d =>
      match wrapped.dictOf a with
      | .error e => .error e
      | .ok o =>
        let d' := dictUpdate d (o.getD [])
        let w := if a == "__dict__" then { w with dict := d' }
          else { w with others := setAttr w.others a d' }
        updateLoop wrapped rest w

/-- `update_wrapper`, Lib/functools.py:35-63. `self` is the wrapped object as an attribute value, and the
assignment at :61 comes last so that `__dict__` cannot overwrite it. -/
def updateWrapper {α : Type} (w : Wrapper α) (wrapped : Wrapped α) (self : α)
    (assigned updated : List String) : Py (Wrapper α) :=
  match assignLoop wrapped assigned w with
  | .error e => .error e
  | .ok w =>
    match updateLoop wrapped updated w with
    | .error e => .error e
    | .ok w => wrapperSet w "__wrapped__" self

/-- `WRAPPER_ASSIGNMENTS`, Lib/functools.py:32-33. -/
def wrapperAssignments : List String :=
  ["__module__", "__name__", "__qualname__", "__doc__", "__annotate__", "__type_params__"]

/-- `WRAPPER_UPDATES`, Lib/functools.py:34. -/
def wrapperUpdates : List String := ["__dict__"]

/-- The arguments of `update_wrapper` as objects a `partial` can hold. -/
inductive WArg (α : Type) where
  | wrapper (w : Wrapper α)
  | wrapped (w : Wrapped α) (self : α)
  | names (l : List String)

/-- `update_wrapper`'s own identity, for the `Called` that `partial` makes. -/
def updateWrapperId : Nat := 35

/-- Running a `Called` of `update_wrapper`: the keyword names are the parameters. -/
def runUpdateWrapper {α : Type} (c : Called (WArg α)) : Py (Wrapper α) :=
  match c.id, c.args, c.kw.lookup "wrapped", c.kw.lookup "assigned", c.kw.lookup "updated" with
  | 35, [.wrapper w], some (.wrapped d self), some (.names a), some (.names u) =>
    updateWrapper w d self a u
  | _, _, _, _, _ => .error (.typeError "~update_wrapper() got unexpected arguments")

/-- `wraps`, Lib/functools.py:65-77: `partial(update_wrapper, wrapped=..., assigned=..., updated=...)`. Each argument is
any object, so `Placeholder` too, which `partial` refuses as a keyword. -/
def wrapsP {α : Type} (wrapped assigned updated : PArg (WArg α)) : Py (Fn (WArg α)) :=
  partialNewC none (.base updateWrapperId) [] [("wrapped", wrapped), ("assigned", assigned), ("updated", updated)]

def wraps {α : Type} (wrapped : Wrapped α) (self : α) (assigned updated : List String) : Py (Fn (WArg α)) :=
  wrapsP (.val (.wrapped wrapped self)) (.val (.names assigned)) (.val (.names updated))

/-- `wraps(...)(wrapper)`. -/
def wrapsCall {α : Type} (p : Fn (WArg α)) (w : Wrapper α) : Py (Wrapper α) :=
  match callFn p [.wrapper w] [] with
  | .error e => .error e
  | .ok c => runUpdateWrapper c

/-! ### `lru_cache` as a decorator -/

/-- What `lru_cache(...)(f)` builds. -/
structure LruRec where
  mode : LruMode
  /-- `wrapper.cache_parameters()`, :599 and :590. -/
  maxsize : Option Int
  typed : Bool
  deriving Repr, DecidableEq

/-- `lru_cache(maxsize, typed)`, Lib/functools.py:581-601, applied to a user function, with the twin's
`_lru_cache_wrapper` given as `mode`. `update_wrapper` follows in the same call; it reads `f`, and any
failure of it is `fail`. -/
def lruDecorate (mode : Option Int → Py LruMode) (arg : MaxsizeArg) (typed : Bool) (fail : Option PyExc) :
    Py LruRec :=
  match lruCacheArg arg with
  | .error e => .error e
  | .ok m =>
    match mode m with
    | .error e => .error e
    | .ok w =>
      match fail with
      | some e => .error e
      | none => .ok ⟨w, m, typed⟩

/-- `cache(user_function)`, Lib/functools.py:747-749. -/
def cacheDecorate (mode : Option Int → Py LruMode) (fail : Option PyExc) : Py LruRec :=
  lruDecorate mode .none false fail

/-- What the `__dict__` of a cached function holds. `id` tells caches apart. `typed` is `cache_parameters()` as given: any
object. -/
inductive LruAttr (τ : Type) where
  | params (maxsize : Option Int) (typed : τ)
  | info (id : Nat)
  | clear (id : Nat)
  | other (id : Nat)
  deriving Repr, DecidableEq

/-- The `__dict__` of a cached function before `update_wrapper`. The Python wrapper is a function that was given
`cache_info` and `cache_clear` at Lib/functools.py:733-734; the C one has them as methods of its type, which are not in the
`__dict__`. Both get `cache_parameters` at :590 and :599. -/
def lruDict {τ : Type} (py : Bool) (id : Nat) (m : Option Int) (t : τ) : Attrs (LruAttr τ) :=
  (if py then [("cache_info", .info id), ("cache_clear", .clear id)] else []) ++ [("cache_parameters", .params m t)]

/-- `lru_cache(maxsize, typed)(f)`, Lib/functools.py:581-601, with the real `update_wrapper` at :591 and :600, on an object
that is its own attribute table. `id` is this cache, and `self` it as an attribute value. -/
def lruBuild {τ : Type} (py : Bool) (id : Nat) (mode : Option Int → Py LruMode) (arg : MaxsizeArg) (t : τ)
    (user : Wrapped (LruAttr τ)) (self : LruAttr τ) : Py (LruMode × Wrapper (LruAttr τ)) :=
  match lruCacheArg arg with
  | .error e => .error e
  | .ok m =>
    match mode m with
    | .error e => .error e
    | .ok w =>
      match updateWrapper { dict := lruDict py id m t } user self wrapperAssignments wrapperUpdates with
      | .error e => .error e
      | .ok r => .ok (w, r)

/-- `cache(user_function)`, Lib/functools.py:747-749, with its user function and the real `update_wrapper`:
`lru_cache(maxsize=None)(user_function)`, in the twin `py`, where `no` is `False`. -/
def cacheBuild {τ : Type} (py : Bool) (id : Nat) (callable : Bool) (no : τ) (user : Wrapped (LruAttr τ))
    (self : LruAttr τ) : Py (LruMode × Wrapper (LruAttr τ)) :=
  lruBuild py id (if py then wrapperPyMode callable else wrapperCMode callable) .none no user self

/-- A cached function as the thing being wrapped: `__dict__` is its table. -/
def lruAsWrapped {τ : Type} (w : Wrapper (LruAttr τ)) : Wrapped (LruAttr τ) :=
  ⟨fun _ => .ok none, fun _ => .ok (some w.dict)⟩

/-! ### `_warn_python_reduce_kwargs` -/

/-- The text of the warning, Lib/functools.py:1188-1192. -/
def reduceKwMessage : String :=
  "Calling functools.reduce with keyword arguments \"function\" or \"sequence\" is deprecated in Python 3.14 and will be forbidden in Python 3.16."

/-- The `wrapper` of `_warn_python_reduce_kwargs`, Lib/functools.py:1182-1196. `warn` is `warnings.warn(...)` with its
text, which raises under `-W error`, and `pyReduce` is the function it wraps. The second component is what it warned with. -/
def reduceWarnWrapper {α β : Type} (warn : String → Py Unit) (pyReduce : List α → List (String × α) → Py β)
    (args : List α) (kw : List (String × α)) : Py β × Option String :=
  let names := kw.map (·.1)
  if names.contains "function" || names.contains "sequence" then
    match warn reduceKwMessage with
    | .error e => (.error e, some reduceKwMessage)
    | .ok _ => (pyReduce args kw, some reduceKwMessage)
  else (pyReduce args kw, none)

/-! ### `cached_property` -/

/-- What `instance.__dict__` is. `none` is `AttributeError`, as with `__slots__`, and `raises` any other exception from the
read. A `dict` may have a `get` that raises, and a store that raises: a `TypeError` is what a `mappingproxy` does, and
`isType` says whether the exception is one, or a subclass. -/
inductive InstDict (α : Type) where
  | none
  | raises (e : PyExc)
  | dict (d : Attrs α) (getFail : Option PyExc) (setFail : Option (PyExc × Bool))

/-- A `cached_property`. `read` gives `func.__doc__` and `func.__module__`. -/
structure CachedProp (α : Type) where
  /-- The function: it gets the instance's dict, which it may change, and gives its result and the dict, which it leaves
  changed even if it raises. -/
  func : Attrs α → Py α × Attrs α
  attrname : Option String
  doc : α
  module : α

/-- `cached_property.__init__`, Lib/functools.py:1138-1142: reading `__doc__` or `__module__` may fail,
`AttributeError` included, and the object is not built. -/
def cachedNew {α : Type} (func : Attrs α → Py α × Attrs α) (read : String → Py (Option α)) :
    Py (CachedProp α) :=
  match read "__doc__" with
  | .error e => .error e
  | .ok none => .error (.named "AttributeError" "~object has no attribute '__doc__'")
  | .ok (some d) =>
    match read "__module__" with
    | .error e => .error e
    | .ok none => .error (.named "AttributeError" "~object has no attribute '__module__'")
    | .ok (some m) => .ok ⟨func, none, d, m⟩

/-- `cached_property.__set_name__`, Lib/functools.py:1144-1151. -/
def setName (attrname : Option String) (name : String) : Py (Option String) :=
  match attrname with
  | none => .ok (some name)
  | some a =>
    if name ≠ a then
      .error (.typeError
        "~Cannot assign the same cached_property to two different names")
    else .ok (some a)

/-- What `cached_property.__get__` gives. -/
inductive CachedOut (α : Type) where
  | self
  | val (v : α)

/-- `cached_property.__get__`, Lib/functools.py:1153-1178: its result, and the instance dict afterwards, when there is
one. `obj` is `none` for class access. The function may have stored under the same name while it ran; the store at :1171
overwrites it. A function that raises leaves the dict as it left it. -/
def cachedGet {α : Type} (c : CachedProp α) (obj : Option (InstDict α)) : Py (CachedOut α) × Option (Attrs α) :=
  match obj with
  | none => (.ok .self, none)
  | some inst =>
    match c.attrname with
    | none =>
      (.error (.typeError "Cannot use cached_property instance without calling __set_name__ on it."),
       match inst with
       | .dict d _ _ => some d
       | _ => none)
    | some name =>
      match inst with
      | .none => (.error (.typeError "~No '__dict__' attribute on instance"), none)
      | .raises e => (.error e, none)
      | .dict d getFail setFail =>
        match getFail with
        | some e => (.error e, some d)
        | none =>
          match d.lookup name with
          | some v => (.ok (.val v), some d)
          | none =>
            match c.func d with
            | (.error e, d') => (.error e, some d')
            | (.ok v, d') =>
              match setFail with
              | some (e, isType) =>
                (.error (if isType then .typeError "~The '__dict__' attribute does not support item assignment" else e),
                 some d')
              | none => (.ok (.val v), some (setAttr d' name v))

/-! ### `singledispatchmethod` -/

/-- What a `singledispatchmethod` wraps. `read` gives attributes for `__qualname__`, `__name__`, `__module__`,
`__doc__`, `__annotate__`, `__type_params__`, with `none` for `AttributeError`. -/
structure SdmFunc (α : Type) where
  callable : Bool
  /-- `hasattr(func, "__get__")`, which any exception but `AttributeError` gets through. -/
  hasGet : Py Bool
  read : String → Py (Option String)
  dictOf : String → Py (Option (Attrs String))
  abstract : Py (Option α)
  impl : MKind α
  /-- `isinstance(func, FunctionType)`. -/
  isFunction : Bool
  /-- What `repr(func)` raises. -/
  reprFail : Option PyExc
  /-- `format(name)` in an f-string, for a value of `__qualname__` or `__name__`. `update_wrapper` keeps only a `str`, but
  a subclass can have its own `__format__`, which can raise. -/
  fmt : String → Py String
  /-- `__annotations__` and `__type_params__`, which are not strings; `none` for `AttributeError`. -/
  objAttr : String → Py (Option α)

/-- `singledispatchmethod(func)`. -/
structure Sdm (α : Type) where
  dispatcher : Dispatcher (MKind α)
  func : SdmFunc α
  /-- The wrapper of `singledispatch`, after `update_wrapper`. -/
  wrapper : Wrapper String

/-- `singledispatch(func)` as `singledispatchmethod` runs it: `funcname` at :1005 and `update_wrapper` at :1011. -/
def sdmDispatcher {α : Type} (object : Cls) (f : SdmFunc α) : Py (Dispatcher (MKind α) × Wrapper String) :=
  match singledispatch object f.impl (f.read "__name__") with
  | .error e => .error e
  | .ok d =>
    match updateWrapper { dict := [] } ⟨f.read, f.dictOf⟩ "<func>" wrapperAssignments wrapperUpdates with
    | .error e => .error e
    | .ok w => .ok (d, w)

/-- The test at Lib/functools.py:1024-1025: `hasattr` is read only for what is not callable, it can raise, and so can the
`repr` in the message. -/
def sdmCheck {α : Type} (f : SdmFunc α) : Py Unit :=
  if f.callable then .ok () else
  match f.hasGet with
  | .error e => .error e
  | .ok true => .ok ()
  | .ok false =>
    match f.reprFail with
    | some e => .error e
    | none => .error (.typeError "~is not callable or a descriptor")

/-- `singledispatchmethod.__init__`, Lib/functools.py:1023-1028. -/
def sdmNew {α : Type} (object : Cls) (f : SdmFunc α) : Py (Sdm α) :=
  match sdmCheck f with
  | .error e => .error e
  | .ok _ =>
    match sdmDispatcher object f with
    | .error e => .error e
    | .ok (d, w) => .ok ⟨d, f, w⟩

/-- `singledispatchmethod.register`, Lib/functools.py:1030-1035: `func=method`. -/
def sdmRegister {α : Type} (W : World) (tok : Nat) (s : Sdm α) (cls : RegFirst (MKind α))
    (method : Option (MKind α)) : Py (Registered (MKind α) × Sdm α) :=
  match register W tok s.dispatcher cls method with
  | .error e => .error e
  | .ok (r, d) => .ok (r, { s with dispatcher := d })

/-- `singledispatchmethod.__isabstractmethod__`, Lib/functools.py:1040-1042: `none` for the default `False`. -/
def sdmIsAbstract {α : Type} (s : Sdm α) : Py (Option α) := s.func.abstract

/-- `name = x.__qualname__`, falling back to `__name__`, then to `'?'`, on `AttributeError` only:
Lib/functools.py:1045-1051, and :1078-1084 through `__getattr__`. -/
def nameOf (read : String → Py (Option String)) : Py String :=
  match read "__qualname__" with
  | .error e => .error e
  | .ok (some q) => .ok q
  | .ok none =>
    match read "__name__" with
    | .error e => .error e
    | .ok (some n) => .ok n
    | .ok none => .ok "?"

/-- `singledispatchmethod.__repr__`, Lib/functools.py:1044-1052. -/
def sdmRepr {α : Type} (s : Sdm α) : Py String :=
  match nameOf s.func.read with
  | .error e => .error e
  | .ok n =>
    match s.func.fmt n with
    | .error e => .error e
    | .ok t => .ok ("<single dispatch method descriptor " ++ t ++ ">")

/-- `_singledispatchmethod_get(unbound, obj, cls)`. `module` and `doc` are the instance attributes it sets,
`none` when the read raised `AttributeError`. -/
structure SdmGet (α : Type) where
  unbound : Sdm α
  obj : Option α
  cls : α
  module : Option String
  doc : Option String
  /-- `_dispatch_arg_index`, Lib/functools.py:1064-1066. -/
  index : Nat

/-- `1 if obj is None and isinstance(func, FunctionType) else 0`, Lib/functools.py:1066. -/
def dispatchIndex {α : Type} (s : Sdm α) (obj : Option α) : Nat :=
  match obj with
  | none => if s.func.isFunction then 1 else 0
  | some _ => 0

/-- `singledispatchmethod.__get__`, :1037-1038, with `_singledispatchmethod_get.__init__`, :1055-1075. -/
def sdmGet {α : Type} (s : Sdm α) (obj : Option α) (cls : α) : Py (SdmGet α) :=
  match s.func.read "__module__" with
  | .error e => .error e
  | .ok m =>
    match s.func.read "__doc__" with
    | .error e => .error e
    | .ok d => .ok ⟨s, obj, cls, m, d, dispatchIndex s obj⟩

/-- `_singledispatchmethod_get.__getattr__`, Lib/functools.py:1114-1120: a bare `AttributeError` outside the
five names, and a read of the function inside them. -/
def sdmGetattr {α : Type} (g : SdmGet α) (name : String) : Py (Option String) :=
  if name ∉ ["__name__", "__qualname__", "__isabstractmethod__", "__annotations__", "__type_params__"] then
    .ok none
  else g.unbound.func.read name

/-- `_singledispatchmethod_get.__getattr__`, Lib/functools.py:1114-1120, with what each of the five names holds: a name is
a string, `__isabstractmethod__` is the attribute `singledispatchmethod.__isabstractmethod__` reads, and the other two are
any object. -/
def sdmGetattrAny {α : Type} (g : SdmGet α) (name : String) : Py (Option (String ⊕ α)) :=
  if name = "__isabstractmethod__" then
    match g.unbound.func.abstract with
    | .error e => .error e
    | .ok v => .ok (v.map .inr)
  else if name = "__annotations__" ∨ name = "__type_params__" then
    match g.unbound.func.objAttr name with
    | .error e => .error e
    | .ok v => .ok (v.map .inr)
  else
    match sdmGetattr g name with
    | .error e => .error e
    | .ok v => .ok (v.map .inl)

/-- `_singledispatchmethod_get.__repr__`, Lib/functools.py:1077-1088. -/
def sdmGetRepr {α : Type} (g : SdmGet α) (repr : α → Py String) : Py String :=
  match nameOf (sdmGetattr g) with
  | .error e => .error e
  | .ok n =>
    match g.unbound.func.fmt n with
    | .error e => .error e
    | .ok t =>
      match g.obj with
      | none => .ok ("<single dispatch method " ++ t ++ ">")
      | some o =>
        match repr o with
        | .error e => .error e
        | .ok r => .ok ("<bound single dispatch method " ++ t ++ " of " ++ r ++ ">")

/-- `method.__get__(obj, cls)` and the call, Lib/functools.py:1098-1112. `index` is `_dispatch_arg_index`: when it is 1, a
`staticmethod` and anything that comes back as a `MethodType` drop `args[0]`, and an object without `__get__` is called
as it is. -/
def implCall {α : Type} (impl : MKind α) (obj : Option α) (cls : α) (index : Nat) (args : List α)
    (kw : List (String × α)) : Py (Called α) :=
  let rest := if index = 1 then args.drop 1 else args
  match impl with
  | .fn id =>
    match obj with
    | none => .ok ⟨id, args, kw⟩
    | some o => .ok ⟨id, o :: rest, kw⟩
  | .classm id => .ok ⟨id, cls :: rest, kw⟩
  | .staticm id => .ok ⟨id, rest, kw⟩
  | .obj f => callFn f args kw
  | .partialObj f =>
    match obj with
    | none => callFn f args kw
    | some o => callFn (.bound f o) rest kw
  | .custom get _ call =>
    match get obj with
    | .error e => .error e
    | .ok none => callFn call args kw
    | .ok (some nf) =>
      match nf with
      | .bound .. => callFn nf rest kw
      | _ => callFn nf args kw

/-- `_singledispatchmethod_get.__call__`, Lib/functools.py:1090-1112. `classOf` is `.__class__` of the dispatch
argument, which may raise. -/
def sdmCall {α : Type} (W : World) (fuel tok : Nat) (g : SdmGet α) (classOf : α → Py Cls) (args : List α)
    (kw : List (String × α)) : Py (Called α) × Dispatcher (MKind α) :=
  let d := g.unbound.dispatcher
  match args with
  | [] =>
    match g.unbound.func.read "__name__" with
    | .error e => (.error e, d)
    | .ok n =>
      match g.unbound.func.fmt (n.getD "singledispatchmethod method") with
      | .error e => (.error e, d)
      | .ok t => (.error (.typeError (t ++ " requires at least 1 positional argument")), d)
  | _ :: _ =>
    match args[g.index]? with
    | none => (.error (.indexError "tuple index out of range"), d)
    | some a =>
      match classOf a with
      | .error e => (.error e, d)
      | .ok k =>
        match dispatch W fuel tok d k with
        | (.error e, d) => (.error e, d)
        | (.ok none, d) => (.error (.typeError "'NoneType' object is not callable"), d)
        | (.ok (some impl), d) => (implCall impl g.obj g.cls g.index args kw, d)

/-- `_singledispatchmethod_get.__wrapped__`, :1122-1124. -/
def sdmWrapped {α : Type} (g : SdmGet α) : SdmFunc α := g.unbound.func

/-- `_singledispatchmethod_get.register`, :1126-1128: the bound `register` of the `singledispatchmethod`. -/
def sdmGetRegister {α : Type} (W : World) (tok : Nat) (g : SdmGet α) :
    RegFirst (MKind α) → Option (MKind α) → Py (Registered (MKind α) × Sdm α) :=
  sdmRegister W tok g.unbound

end PyLean.CoreLibs.Functools
