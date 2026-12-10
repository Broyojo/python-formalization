import PyLean.ImportSys.MetaBucket

/-!
`importlib.metadata` (CPython 3.15.2): `functools.lru_cache`'s bounded wrapper as the caches here
use it (`Modules/_functoolsmodule.c:1237-1296, 1408-1616, 1745-1820`), `_functools.method_cache`
(`_functools.py:8-87`), `_clear_after_fork` (`__init__.py:804-815`), `FastPath`
(`__init__.py:818-873`) and `MetadataPathFinder._search_paths`/`invalidate_caches`
(`:999-1009`).

Caches are state, per object: the class-level `lru_cache` of `FastPath.__new__` at a lens `N`,
and each `FastPath` instance's attributes (`root`, the `joinpath` that `zip_children` stores on
the instance, and the per-instance `lru_cache` that `method_cache` stores as the instance
attribute `lookup`) at the lens `F self`. Scope (stated limits): cache keys hash and compare
without user code (`K` is their equality: `root` is a `str` as `sys.path` documents, `mtime` a
float or `None`); `FastPath` is not subclassed; the externals `FX` are the OS and `zipfile`
calls.
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O β : Type}

/-- `with suppress(*cs): return x` (`Lib/contextlib.py:521-534`, `suppressExit`) for a body of
any type: the value, or `none` when the exception was suppressed. -/
def suppressT (d : D S O) (cs : List String) (x : R S O β) : R S O (Option β) :=
  RE.catchIf (fun _ => true) (do let v ← x; pure (some v)) (fun e => do
    let _ ← suppressExit d cs e
    pure none)

/-! ### The bounded `lru_cache` wrapper -/

/-- An `_lru_cache_wrapper`'s cache: `(key, result)` links, oldest first (its dict and its
doubly linked list kept together). -/
structure Lru (O : Type) where
  ents : List (V O × V O) := []

/-- `lru_cache_make_key` (`:1237-1296`) for positional arguments, `typed=False`: one exact `str`
or `int` argument is the key itself, otherwise the tuple of the arguments. -/
def lruKey : List (V O) → V O
  | [a@(.str _)] => a
  | [a@(.int _)] => a
  | args => .tup args

/-- Move the link of `key` to the most recent end (`lru_cache_extract_link`,
`lru_cache_append_link`). -/
def lruTouch (K : V O → V O → Bool) (c : Lru O) (key : V O) (r : V O) : Lru O :=
  { ents := c.ents.filter (fun p => !K p.1 key) ++ [(key, r)] }

/-- `bounded_lru_cache_wrapper` (`:1589-1616`) with `maxsize`: the key (`lruKey`; scope: its
hash and lookup run no user code); a hit moves the link to the most recent end and returns its
result without calling (`:1408-1430`); a miss calls the function (`call`; its exception
propagates, nothing stored, `:1450-1453`); then, on the cache as the call LEFT it
(`bounded_lru_cache_update_lock_held`, `:1443-1586`): the key added meanwhile returns the result
without storing (`:1458-1465`); fewer than `maxsize` links (or none): a new link at the most
recent end (`:1479-1503`); full: the OLDEST link evicted and the new one appended
(`:1516-1585`). -/
def lruCall (K : V O → V O → Bool) (maxsize : Nat) (N : Lens S (Lru O)) (key : V O)
    (call : R S O (V O)) : R S O (V O) := do
  let c ← rdL N
  match c.ents.find? (fun p => K p.1 key) with
  | some (_, r) => do
    wrL N (lruTouch K c key r)
    pure r
  | none => do
    let r ← call
    let c1 ← rdL N
    if c1.ents.any (fun p => K p.1 key) then pure r
    else if c1.ents.length < maxsize ∨ c1.ents = [] then do
      wrL N { ents := c1.ents ++ [(key, r)] }
      pure r
    else do
      wrL N { ents := c1.ents.tail ++ [(key, r)] }
      pure r

/-- `cache_clear()` (`:1796-1815`): every link dropped. -/
def lruClear (N : Lens S (Lru O)) : R S O Unit := wrL N {}

/-! ### `method_cache` -/

/-- The externals `method_cache`'s wrapper calls. -/
structure MCX (S O : Type) where
  /-- `types.MethodType(method, self)` (`method_new`: `TypeError` for a non-callable method or a
  `None` instance; no user code otherwise). -/
  methodType : V O → V O → R S O (V O)
  /-- `functools.lru_cache()(f)`: a new `_lru_cache_wrapper` (`update_wrapper` copies the
  bound method's attributes). -/
  lruWrap : V O → R S O (V O)
  /-- `setattr(obj, name, value)` (`PyObject_SetAttr`; a non-`str` name is `TypeError`, a user
  `__setattr__` may run). -/
  setattr : V O → V O → V O → R S O Unit

/-- `method_cache(method, cache_wrapper=None)`, `_functools.py:75`: `cache_wrapper or
functools.lru_cache()`: the truth of `cache_wrapper` (user `__bool__`, may raise); a false one is
replaced by `lru_cache()` (`none`). `wrapper.cache_clear = lambda: None` (`:85`) is the
`mcClearBefore` below; the result is `wrapper`. -/
def mcInit (d : D S O) (cacheWrapper : V O) : R S O (Option (V O)) := do
  if ← d.truth cacheWrapper then pure (some cacheWrapper) else pure none

/-- `wrapper.cache_clear()` before the first call (`:85`): `None`, nothing cleared. -/
def mcClearBefore : R S O (V O) := pure .none

/-- `wrapper(self, *args, **kwargs)`, `_functools.py:77-82`: `bound_method =
types.MethodType(method, self)`, `cached_method = cache_wrapper(bound_method)` (the chosen
wrapper called, or a new `lru_cache`), `setattr(self, method.__name__, cached_method)` (the
`__name__` read first, then the store, so later lookups on this instance find it before the
class's `wrapper`), then `cached_method(*args, **kwargs)`; each step may raise and stops the rest. -/
def mcWrapper (d : D S O) (MC : MCX S O) (method : V O) (cw : Option (V O)) (self : V O)
    (args : List (V O)) (kw : List (String × V O)) : R S O (V O) := do
  let bm ← MC.methodType method self
  let cached ← match cw with
    | some w => d.call w [bm] []
    | none => MC.lruWrap bm
  let nm ← d.getattr method "__name__"
  MC.setattr self nm cached
  d.call cached args kw

/-! ### `FastPath` -/

/-- A `FastPath` instance's attributes: `root`, the `joinpath` `zip_children` stored on it, and
the per-instance cache `method_cache` stored as its attribute `lookup`. -/
structure FPObj (O : Type) where
  root : V O := .none
  joinpath : Option (V O) := none
  lookup : Option (Lru O) := none

/-- The OS and `zipfile` calls of `FastPath`. -/
structure FX (S O : Type) where
  /-- `object.__new__(FastPath)` (`super().__new__(cls)`): a new instance; no user code. -/
  alloc : R S O (V O)
  /-- `os.listdir(p)`: the entries (may raise `OSError`, `TypeError`, `ValueError`). -/
  listdir : V O → R S O (List (V O))
  /-- `zipfile.Path(root)` (may raise). -/
  zipPath : V O → R S O (V O)
  /-- `os.stat(p).st_mtime` (may raise `OSError`, and `TypeError`/`ValueError` for a bad path). -/
  stMtime : V O → R S O (V O)
  /-- `pathlib.Path(a, b)` (may raise). -/
  path2 : V O → V O → R S O (V O)
  /-- `hasattr(os, 'register_at_fork')` (POSIX). -/
  hasFork : Bool
  /-- `os.register_at_fork(after_in_child=f)` for `f` the action given. -/
  registerAtFork : R S O Unit → R S O Unit
  /-- `Lookup(self)` (`Lookup.__init__`, `lookupInit`) for the instance, made from its
  `children()`. -/
  mkLookup : V O → List (V O) → R S O (V O)

/-- `_clear_after_fork(cached)`, `__init__.py:804-815` (under `@passthrough`, which returns
`cached`): `getattr(os, 'register_at_fork', noop)(after_in_child=cached.cache_clear)`: on POSIX the
child's action clears exactly that cache; elsewhere `noop` does nothing. -/
def clearAfterFork (X : FX S O) (N : Lens S (Lru O)) : R S O Unit :=
  if X.hasFork then X.registerAtFork (lruClear N) else pure ()

/-- `FastPath(root)` (`type_call`): `__new__` is `_clear_after_fork(lru_cache()(__new__))`
(`:834-837`), an `_lru_cache_wrapper` (not wrapped in `staticmethod`; its `__get__` without an
instance is itself) called with `(cls, root)`: the key `(cls, root)`, a miss runs
`super().__new__(cls)`; then `__init__` (`:839-840`) sets `self.root = root` on the instance
returned, cached or new (its other attributes kept). -/
def fpCall (K : V O → V O → Bool) (X : FX S O) (N : Lens S (Lru O)) (F : V O → Lens S (FPObj O))
    (cls root : V O) : R S O (V O) := do
  let o ← lruCall K 128 N (lruKey [cls, root]) X.alloc
  let st ← rdL (F o)
  wrL (F o) { st with root := root }
  pure o

/-- `FastPath.joinpath(child)`, `:842-843`, as `path.joinpath` resolves it: the instance attribute
`zip_children` stored (`zip_path.joinpath`) is called if present; otherwise the method:
`pathlib.Path(self.root, child)`. -/
def fpJoinpath (d : D S O) (X : FX S O) (F : V O → Lens S (FPObj O)) (self child : V O) : R S O (V O) := do
  let st ← rdL (F self)
  match st.joinpath with
  | some f => d.call f [child] []
  | none => X.path2 st.root child

/-- `child.split(posixpath.sep, 1)[0]`: for an exact `str` the part before the first `/` (no
user code); otherwise `child.split('/', 1)` and `[0]` through the dispatcher. -/
def firstSeg (d : D S O) (T : Ext S O) (child : V O) : R S O (V O) :=
  match child with
  | .str s => pure (.str (s.takeWhile (· ≠ 47)))
  | _ => do
    let parts ← callm d child "split" [.str [47], .int 1]
    T.getitem parts (.int 0)

/-- `dict.fromkeys(gen)` over the generator `(child.split(posixpath.sep, 1)[0] for child in names)`:
`next(names)` (its end, or a `StopIteration`, is the generator's end), the key (in the
generator: a `StopIteration` is `RuntimeError`), inserted if new (`K`; scope: `str` keys). -/
def zipKeys (d : D S O) (T : Ext S O) (K : V O → V O → Bool) (it : V O) :
    Nat → List (V O) → R S O (List (V O))
  | 0, _ => RE.raise fuelE
  | n + 1, acc => do
    match ← pyNext (d.next it) with
    | none => pure acc
    | some child => do
      let k ← genGuard (firstSeg d T child)
      zipKeys d T K it n (if acc.any (K · k) then acc else acc ++ [k])

/-- `FastPath.zip_children()`, `:852-860`: `zipfile.Path(self.root)`, `names =
zip_path.root.namelist()`, then `self.joinpath = zip_path.joinpath` (stored on the instance), then
the generator's `iter(names)` (at its creation) and `dict.fromkeys` of it: the keys. -/
def fpZipChildren (d : D S O) (T : Ext S O) (K : V O → V O → Bool) (X : FX S O)
    (F : V O → Lens S (FPObj O)) (self : V O) (fuel : Nat) : R S O (List (V O)) := do
  let st ← rdL (F self)
  let zp ← X.zipPath st.root
  let zr ← d.getattr zp "root"
  let names ← callm d zr "namelist" []
  let jp ← d.getattr zp "joinpath"
  let st1 ← rdL (F self)
  wrL (F self) { st1 with joinpath := some jp }
  let it ← d.iter names
  zipKeys d T K it fuel []

/-- `FastPath.children()`, `:845-850`: under `suppress(Exception)`, `os.listdir(self.root or
'.')` (the truth of `root` first); under another `suppress(Exception)`, `self.zip_children()`;
otherwise `[]`. An exception group with a leaf that is not an `Exception` is split
(`suppressExit`). -/
def fpChildren (d : D S O) (T : Ext S O) (K : V O → V O → Bool) (X : FX S O)
    (F : V O → Lens S (FPObj O)) (self : V O) (fuel : Nat) : R S O (List (V O)) := do
  let r1 ← suppressT d ["Exception"] (do
    let st ← rdL (F self)
    let t ← d.truth st.root
    X.listdir (if t then st.root else .str [46]))
  match r1 with
  | some names => pure names
  | none => do
    let r2 ← suppressT d ["Exception"] (fpZipChildren d T K X F self fuel)
    match r2 with
    | some ks => pure ks
    | none => pure []

/-- `FastPath.mtime`, `:865-869`: under `suppress(OSError)`, `os.stat(self.root).st_mtime`;
otherwise `self.lookup.cache_clear()`: the instance's `lookup` cache cleared when `method_cache`
stored one, else the class wrapper's `lambda: None`; the result `None`. A `TypeError` or
`ValueError` from `os.stat` (a non-path root, an embedded NUL) propagates. -/
def fpMtime (d : D S O) (X : FX S O) (F : V O → Lens S (FPObj O)) (self : V O) : R S O (V O) := do
  let st ← rdL (F self)
  match ← suppressT d ["OSError"] (X.stMtime st.root) with
  | some m => pure m
  | none => do
    let st1 ← rdL (F self)
    match st1.lookup with
    | some _ => wrL (F self) { st1 with lookup := some {} }
    | none => pure ()
    pure .none

/-- `self.lookup(mtime)` (`:871-873`, `@method_cache`): the instance attribute (the cached bound
method) when present: `lruCall` on the instance's cache with the key `mtime` (an exact `int` or
`str` itself, else `(mtime,)`); otherwise the class's `wrapper` (`mcWrapper` with
`lru_cache()`): a new empty cache stored on the instance, then called. A miss runs `Lookup(self)`
over `self.children()`. -/
def fpLookup (d : D S O) (T : Ext S O) (K : V O → V O → Bool) (X : FX S O)
    (F : V O → Lens S (FPObj O)) (self mtime : V O) (fuel : Nat) : R S O (V O) := do
  let st ← rdL (F self)
  match st.lookup with
  | some _ => pure ()
  | none => wrL (F self) { st with lookup := some {} }
  let L : Lens S (Lru O) :=
    ⟨fun s => ((F self).get s).lookup.getD {}, fun s c => (F self).set s { (F self).get s with lookup := some c }⟩
  lruCall K 128 L (lruKey [mtime]) (do
    let cs ← fpChildren d T K X F self fuel
    X.mkLookup self cs)

/-- `FastPath.search(name)`, `:862-863`: `self.lookup(self.mtime).search(name)`: the attribute
`self.lookup` is read first (no user code), then the property `mtime`, then the call, then
`.search(name)` on the `Lookup`. -/
def fpSearch (d : D S O) (T : Ext S O) (K : V O → V O → Bool) (X : FX S O)
    (F : V O → Lens S (FPObj O)) (self name : V O) (fuel : Nat) : R S O (V O) := do
  let m ← fpMtime d X F self
  let lk ← fpLookup d T K X F self m fuel
  callm d lk "search" [name]

/-! ### `MetadataPathFinder` -/

/-- `MetadataPathFinder.invalidate_caches()`, `:1007-1009`: `FastPath.__new__.cache_clear()`. -/
def mpfInvalidate (N : Lens S (Lru O)) : R S O (V O) := do
  lruClear N
  pure .none

/-- The chain `_search_paths` returns: the iterator of `paths` (`map`'s), the current
`Lookup.search` result's iterator, and whether the source is exhausted. -/
structure SpChain (O : Type) where
  src : V O
  cur : Option (V O) := none
  done : Bool := false

/-- `MetadataPathFinder._search_paths(name, paths)`, `:999-1005`: `Prepared(name)` (for a `str` or
`None`: no user code; `prep` is that object), then the generator over `map(FastPath, paths)`
whose creation takes `iter(paths)` (`map_new`, at once); `itertools.chain.from_iterable` of it. -/
def searchPaths (d : D S O) (paths : V O) : R S O (SpChain O) := do
  let it ← d.iter paths
  pure { src := it }

/-- `next()` of that chain (`chain_next_lock_held`, `Modules/itertoolsmodule.c:1967-2003`):
without a current iterator, `next()` of the generator: its `FOR_ITER` on the `map`: `next(paths)`
then `FastPath(path)` (`map_next`; a `StopIteration` from either is the generator's end), then
`path.search(prepared)` in the frame (a `StopIteration` is `RuntimeError`); its end or exception
clears the source; then `iter()` of the result (failing clears the
source); then the current iterator's `next`: an item returned, its end moves on, another
exception propagates (the chain kept). -/
def spNext (d : D S O) (T : Ext S O) (K : V O → V O → Bool) (X : FX S O) (N : Lens S (Lru O))
    (F : V O → Lens S (FPObj O)) (cls prep : V O) (fuel : Nat) : Nat → SpChain O →
      R S O (Except (PE O) (Option (V O)) × SpChain O)
  | 0, _ => RE.raise fuelE
  | n + 1, c =>
    if c.done then pure (.ok none, c)
    else match c.cur with
    | some it => do
      match ← tryRL (pyNext (d.next it)) with
      | .ok (some x) => pure (.ok (some x), c)
      | .ok none => spNext d T K X N F cls prep fuel n { c with cur := none }
      | .error e => pure (.error e, c)
    | none => do
      let r ← tryRL (do
        match ← pyNext (do
            match ← d.next c.src with
            | none => pure none
            | some p => do
              let fp ← fpCall K X N F cls p
              pure (some fp)) with
        | none => pure none
        | some fp => do
          let res ← genGuard (fpSearch d T K X F fp prep fuel)
          pure (some res))
      match r with
      | .error e => pure (.error e, { c with done := true })
      | .ok none => pure (.ok none, { c with done := true })
      | .ok (some res) => do
        match ← tryRL (d.iter res) with
        | .error e => pure (.error e, { c with done := true })
        | .ok it => spNext d T K X N F cls prep fuel n { c with cur := some it }

end PyLean.ImportSys.Meta
