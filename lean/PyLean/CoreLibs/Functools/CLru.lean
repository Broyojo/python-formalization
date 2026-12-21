import PyLean.CoreLibs.Functools.CPartial
import PyLean.CoreLibs.Functools.LruProps

/-!
`lru_cache_new`, `lru_cache_call` and `cache_info`, Modules/_functoolsmodule.c:1620-1692, :1745-1751 and :1770-1786, with
`PyArg_ParseTupleAndKeywords` (`vgetargskeywords_impl`, Python/getargs.c:1672-2012) for formats whose arguments are all required, and their twin
`_lru_cache_wrapper`, Lib/functools.py:604-735.
-/

namespace PyLean.CoreLibs.Functools.CRow

open PyLean PyLean.CoreLibs.Functools

/-! ### Required arguments, `vgetargskeywords_impl` -/

/-- `PyDict_GetItemStringRef(kwargs, name)`, Objects/dictobject.c: a lookup of a fresh exact `str`. A stored exact `str`
matches by text; a stored `str` subclass of the same hash runs its `__eq__` (`E`), which can raise. -/
def kLookupStr {β : Type} (E : KEnv Unit) (name : String) : List (KKey × β) → Py (Option β)
  | [] => .ok none
  | (k, v) :: rest =>
    if k.hash ≠ .str name then kLookupStr E name rest
    else if k.exact then (if k.s = name then .ok (some v) else kLookupStr E name rest)
    else
      match (E.eq k ⟨0, name, true, .str name⟩ ()).1 with
      | .error e => .error e
      | .ok true => .ok (some v)
      | .ok false => kLookupStr E name rest

/-- The loop of `vgetargskeywords_impl`, Python/getargs.c:1759-1893, when no argument is optional and none positional-only:
argument `i` is `args[i]`, :1826-1828, or else looked up by name while keywords remain, :1829-1841, and converted at once,
:1846-1855, so a conversion error comes before a later missing argument; a missing one is "missing required argument",
:1857-1875. The
result is the converted values and the number of keywords not consumed. -/
def parseReqLoop {α β : Type} (E : KEnv Unit) (fname : String) (conv : Nat → α → Py β) (args : List α)
    (kw : List (KKey × α)) : List String → Nat → Nat → Py (List β × Nat)
  | [], _, nk => .ok ([], nk)
  | name :: rest, i, nk => do
    let cur : Option α × Nat ← match args[i]? with
      | some v => pure (some v, nk)
      | none =>
        if nk = 0 then pure (none, nk) else do
          match ← kLookupStr E name kw with
          | some v => pure (some v, nk - 1)
          | none => pure (none, nk)
    match cur with
    | (some v, nk) =>
      let b ← conv i v
      let (bs, nk) ← parseReqLoop E fname conv args kw rest (i + 1) nk
      pure (b :: bs, nk)
    | (none, _) => .error (.typeError s!"{fname}() missing required argument '{name}' (pos {i + 1})")

/-- `PyArg_ParseTupleAndKeywords(args, kwargs, "<formats>:fname", names, ...)` with every argument required:
"takes at most" when there are more arguments than names, :1744-1756, then the loop. Keywords left over after every
argument was found cannot happen here (each one found used up one), so the checks at :1915-2009 are not reached; they are
the last branch. -/
def parseReq {α β : Type} (E : KEnv Unit) (fname : String) (names : List String) (conv : Nat → α → Py β)
    (args : List α) (kw : List (KKey × α)) : Py (List β) :=
  let n := args.length
  let total := n + kw.length
  if total > names.length then
    .error (.typeError s!"{fname}() takes at most {names.length} {if n = 0 then "keyword " else ""}argument{if names.length = 1 then "" else "s"} ({total} given)")
  else do
    let (bs, nk) ← parseReqLoop E fname conv args kw names 0 kw.length
    if nk > 0 then .error (.typeError s!"invalid keyword argument for {fname}()") else pure bs

/-! ### `lru_cache_new` -/

/-- What `lru_cache_new` asks of its arguments: `callable(x)`, `x is None`, `PyObject_IsTrue(x)`, which can raise, and
`PyIndex_Check(x)` with `_PyNumber_Index(x)` (`none` when there is no `__index__`), whose result may be any `int` or an
exception, and the type name. -/
structure LruArgOps (α : Type) where
  callable : α → Bool
  isNone : α → Bool
  truth : α → Py Bool
  index : α → Option (Py Int)
  tname : α → String

/-- The `OOpO` conversions: `p` is the truth test. -/
inductive LArg (α : Type) where
  | obj (a : α)
  | flag (b : Bool)

def lruConv {α : Type} (O : LruArgOps α) : Nat → α → Py (LArg α)
  | 2, v => (O.truth v).map .flag
  | _, v => .ok (.obj v)

/-- A `_lru_cache_wrapper` as C builds it: the wrapper function chosen, `typed`, `maxsize` (`-1` for `None`), the user
function and `cache_info_type`. -/
structure LruObj (α : Type) where
  mode : LruMode
  typed : Bool
  maxsize : Int
  func : α
  cit : α

def lruKeywords : List String := ["user_function", "maxsize", "typed", "cache_info_type"]

/-- `lru_cache_new`, Modules/_functoolsmodule.c:1620-1692: the arguments, the callable check, then `maxsize`: `None` is the
unbounded wrapper with `maxsize = -1`; an object with `__index__` is converted by `PyNumber_AsSsize_t(maxsize_O,
PyExc_OverflowError)` (Objects/abstract.c:1468-1515: any error of `__index__`, or "cannot fit" for an int outside
`Py_ssize_t`), a negative value becomes `0`, and `0` is the uncached wrapper; anything else is a `TypeError`. -/
def lruNewC {α : Type} (O : LruArgOps α) (E : KEnv Unit) (args : List α) (kw : List (KKey × α)) : Py (LruObj α) := do
  let vs ← parseReq E "lru_cache" lruKeywords (lruConv O) args kw
  match vs with
  | [.obj func, .obj maxsizeO, .flag typed, .obj cit] =>
    if !O.callable func then .error (.typeError "the first argument must be callable") else
    if O.isNone maxsizeO then pure ⟨.infinite, typed, -1, func, cit⟩ else
    match O.index maxsizeO with
    | some r =>
      let m ← r
      if m > ssizeMax ∨ m < ssizeMin then
        .error (.overflowError s!"cannot fit '{O.tname maxsizeO}' into an index-sized integer")
      else
        let m := if m < 0 then 0 else m
        pure ⟨if m = 0 then .uncached else .bounded m, typed, m, func, cit⟩
    | none => .error (.typeError "maxsize should be integer or None")
  | _ => .error .modelFuel

/-- What `_lru_cache_wrapper(user_function, maxsize, typed, _CacheInfo)`, Lib/functools.py:604-735, keeps: the branch,
the `maxsize` object and the `typed` object, whose truth is tested at each call by `_make_key`. -/
inductive PyLruMode (α : Type) where
  | uncached
  | infinite
  | bounded (maxsize : α)

structure PyLruObj (α : Type) where
  mode : PyLruMode α
  typed : α
  maxsize : α
  func : α
  cit : α

/-- `_lru_cache_wrapper` with four positional arguments, as `lru_cache` calls it: the callable check, then `maxsize == 0`,
`maxsize is None`, otherwise bounded. `eq0` is `maxsize == 0`, which runs the object's `__eq__`. -/
def lruNewPy {α : Type} (O : LruArgOps α) (eq0 : α → Py Bool) (func maxsize typed cit : α) : Py (PyLruObj α) := do
  if !O.callable func then .error (.typeError "the first argument must be callable") else
  if ← eq0 maxsize then pure ⟨.uncached, typed, maxsize, func, cit⟩
  else if O.isNone maxsize then pure ⟨.infinite, typed, maxsize, func, cit⟩
  else pure ⟨.bounded maxsize, typed, maxsize, func, cit⟩

/-! ### `cache_info` -/

/-- `cache_info_type(hits, misses, maxsize, currsize)`: a call of the type, which may raise; `none` is `None`. -/
abbrev InfoType (β : Type) := Nat → Nat → Option Int → Nat → Py β

/-- `_functools__lru_cache_wrapper_cache_info_impl`, Modules/_functoolsmodule.c:1770-1786: `maxsize == -1`, the unbounded
wrapper, reports `None`, :1774-1780; otherwise the number. -/
def cacheInfoC {α β : Type} (o : LruObj α) (T : InfoType β) (hits misses currsize : Nat) : Py β :=
  if o.maxsize = -1 then T hits misses none currsize
  else T hits misses (some o.maxsize) currsize

/-- `cache_info()`, Lib/functools.py:718-721: `_CacheInfo(hits, misses, maxsize, cache_len())` with the `maxsize` it was
given: `intOf` reads it as `None` or an `int`. -/
def cacheInfoPy {α β : Type} (o : PyLruObj α) (intOf : α → Option Int) (T : InfoType β) (hits misses currsize : Nat) :
    Py β :=
  T hits misses (intOf o.maxsize) currsize

/-! ### `lru_cache_call` -/

/-- The state of a wrapper: the dict and the links of the C wrappers. The uncached wrapper only counts misses. -/
abbrev LruState (K V : Type) := CLru K V

/-- `lru_cache_call`, Modules/_functoolsmodule.c:1745-1751: `self->wrapper(self, args, kwds)`, the function `lru_cache_new`
chose. The two caching wrappers build the key with `lru_cache_make_key(kwd_mark, args, kwds, self->typed)`, in `infinite_lru_cache_wrapper` at :1314 and in
`bounded_lru_cache_get_lock_held` at :1414, and go on as `infinite_lru_cache_wrapper`, :1310-1345, and
`bounded_lru_cache_wrapper`, :1589-1617; the uncached one calls the function at once, :1298-1307. The user function
`f` sees its arguments through their key, which determines them (`makeKeyC` is injective). -/
def lruCallC {α V : Type} [DecidableEq α] (KO : MkKeyOps α) (f : CacheKey α → Nat → Prog (CacheKey α) V) (F : Faults (CacheKey α))
    (none : V) (fuel : Nat) (o : LruObj α) (args : List α) (kwds : List (String × α)) (s : LruState (CacheKey α) V) :
    Py V × LruState (CacheKey α) V :=
  match o.mode with
  | .uncached =>
    -- no key is made; `f` sees the arguments, here as their untyped key
    let r := callNone f fuel (makeKeyC KO args kwds false) s.misses
    (r.1, { s with misses := r.2 })
  | .infinite => callInf f F fuel (makeKeyC KO args kwds o.typed) s
  | .bounded m => callC ⟨m.toNat, f, F, none⟩ fuel (makeKeyC KO args kwds o.typed) s

/-- The `wrapper` of `_lru_cache_wrapper` for each branch, Lib/functools.py:624-716, with `_make_key`, :522-553, whose
`if typed:` runs on each call (`truth`) and whose fast-type test hashes the type (`typeHash`). The bounded state is the
Python one, `PyLru`. -/
def lruCallPy {α V : Type} [DecidableEq α] (KO : MkKeyOps α) (typeHash : α → Py Unit) (truth : Py Bool)
    (f : CacheKey α → Nat → Prog (CacheKey α) V) (F : Faults (CacheKey α)) (none : V) (fuel : Nat) (mode : LruMode)
    (args : List α) (kwds : List (String × α)) (s : LruState (CacheKey α) V) (p : PyLru (CacheKey α) V) :
    Py V × LruState (CacheKey α) V × PyLru (CacheKey α) V :=
  match mode with
  | .uncached =>
    -- no key is made: the miss, then the call, :624-630
    let r := callNone f fuel (makeKeyC KO args kwds false) s.misses
    (r.1, { s with misses := r.2 }, p)
  | .infinite =>
    match makeKeyPyFull KO typeHash truth args kwds with
    | .error e => (.error e, s, p)
    | .ok key => let r := callInf f F fuel key s; (r.1, r.2, p)
  | .bounded m =>
    match makeKeyPyFull KO typeHash truth args kwds with
    | .error e => (.error e, s, p)
    | .ok key => let r := callPy ⟨m.toNat, f, F, none⟩ fuel key p; (r.1, s, r.2)

end PyLean.CoreLibs.Functools.CRow
