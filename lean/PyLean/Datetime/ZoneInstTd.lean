import PyLean.Datetime.ZoneTzpath
import PyLean.Datetime.Delta

/-!
# The timedelta caches of `zoneinfo` (CPython 3.15.2), as object identity

Both twins build the `utcoffset`/`dst` values of a zone through a cache of `timedelta` objects:

* Python: `_load_timedelta(seconds)`, Lib/zoneinfo/_zoneinfo.py:25-27, a
  `functools.lru_cache(maxsize=512)` around `timedelta(seconds=seconds)`; on 3.15.2 the C
  `_functools` bounded wrapper (Modules/_functoolsmodule.c:1408-1612, wrapper :1589-1612);
* C: `load_timedelta`, Modules/_zoneinfo.c:871-891, a dict `TIMEDELTA_CACHE` from the `long`
  value to its timedelta, never trimmed (only `module_clear` empties it, at teardown).

What is observable beyond the value is identity: whether two lookups give the same object
(`z1.utcoffset(None) is z2.utcoffset(None)`). A timedelta object is the shared `zero_delta` or
the `n`-th one allocated (`TdId`).
The values themselves are the reviewed `deltaC`/`loadTimedeltaC`.

Scope: keys are exact `int`s (every caller passes one), so the `lru_cache` key is the `int`
itself (`lru_cache_make_key`, :1245-1252) and hashing and comparing it cannot fail or run code;
`timedelta(seconds=x)` does not re-enter the cache, so the re-check after the call
(:1455-1477) and the eviction's pop (:1529-1556) always find what the list says;
`cache_clear()` is never called by `zoneinfo`.
-/

namespace PyLean.Datetime.Zone.Inst

open PyLean PyLean.Datetime PyLean.Datetime.Zone.Tzpath

/-- `maxsize` of `_load_timedelta`'s cache, _zoneinfo.py:25. -/
def lruMax : Nat := 512

/-- The identity of a timedelta object: the static `zero_delta`, which `new_delta_ex` returns for
every zero `timedelta` (`look_up_delta`, Modules/_datetimemodule.c:3166-3181, called at
:1397-1400), or the `n`-th object allocated. -/
inductive TdId where
  | zero
  | serial (n : Nat)
  deriving DecidableEq

/-- Whether `timedelta` hands out the shared `zero_delta` for this value
(`look_up_delta`, _datetimemodule.c:3175-3179). -/
def deltaInterned (d : Delta) : Bool := d.days == 0 && d.seconds == 0 && d.us == 0

/-- The object a constructor call returns for value `v` when the next allocation is `n`. -/
def newId {V : Type} (intern : V → Bool) (v : V) (n : Nat) : TdId :=
  if intern v then .zero else .serial n

def nextAfter {V : Type} (intern : V → Bool) (v : V) (n : Nat) : Nat :=
  if intern v then n else n + 1

/-- The state of `_load_timedelta`'s `lru_cache`: the keys of the linked list, most recent first;
the result each present key's link holds (the object and its value); the serial the next
allocated timedelta gets. -/
structure Lru (V : Type) where
  keys : List Int
  res : Int → TdId × V
  next : Nat

/-- One call `_load_timedelta(x)`. A hit (`bounded_lru_cache_get_lock_held`, :1408-1440) moves the
link to the most recent end (`lru_cache_extract_link`, `lru_cache_append_link`, :1424-1432) and
returns its object. A miss calls `timedelta(seconds=x)` (`mk x`, through `PyObject_Call` at
:1606; a value with `intern` gives the shared object); an exception passes through and nothing is
cached (:1451-1454); otherwise the object goes into a new link while the dict holds fewer than
`maxsize` keys (:1479-1506), else into the oldest link, whose key is popped and which moves to
the most recent end (:1521-1585). -/
def loadTdPy {V : Type} (mk : Int → ZPy V) (intern : V → Bool) (st : Lru V) (x : Int) :
    Lru V × ZPy (TdId × V) :=
  if x ∈ st.keys then
    ({ st with keys := x :: st.keys.erase x }, .ok (st.res x))
  else
    match mk x with
    | .error e => (st, .error e)
    | .ok v =>
      let keys := if st.keys.length < lruMax then st.keys else st.keys.dropLast
      ({ keys := x :: keys, res := fun k => if k = x then (newId intern v st.next, v) else st.res k,
         next := nextAfter intern v st.next }, .ok (newId intern v st.next, v))

/-- Calls in sequence. -/
def runTdPy {V : Type} (mk : Int → ZPy V) (intern : V → Bool) :
    Lru V → List Int → Lru V × List (ZPy (TdId × V))
  | st, [] => (st, [])
  | st, x :: xs =>
    let (st', r) := loadTdPy mk intern st x
    let (st'', rs) := runTdPy mk intern st' xs
    (st'', r :: rs)

/-- `timedelta(seconds=x)` as `_load_timedelta` builds it: C `delta_new` (`deltaC`), whose
`OverflowError` passes through. -/
def tdOfSeconds (x : Int) : ZPy Delta := liftPy (deltaC 0 x 0 0 0 0 0)

/-- The C cache: the keys present and each one's object (`TIMEDELTA_CACHE`). -/
structure TdDict where
  keys : List Int
  res : Int → TdId
  next : Nat

/-- C `load_timedelta(state, seconds)`, Modules/_zoneinfo.c:871-891: `PyDict_GetItemRef` on
`PyLong_FromLong(seconds)` (:875-879); on a miss `Delta_FromDelta(0, seconds, 0, 1)` (:880-881,
which for the `long` seconds of a TZif offset cannot overflow: `loadTimedeltaC`; zero seconds
give `zero_delta`) and `PyDict_SetDefaultRef` (:883-886). -/
def loadTdC (st : TdDict) (x : Int) : TdDict × TdId :=
  if x ∈ st.keys then (st, st.res x)
  else
    let o : TdId := if x = 0 then .zero else .serial st.next
    ({ keys := x :: st.keys, res := fun k => if k = x then o else st.res k,
       next := if x = 0 then st.next else st.next + 1 }, o)

def runTdC : TdDict → List Int → TdDict × List TdId
  | st, [] => (st, [])
  | st, x :: xs =>
    let (st', r) := loadTdC st x
    let (st'', rs) := runTdC st' xs
    (st'', r :: rs)

/-- The distinct values among `ys` that `timedelta(seconds=y)` accepts, in order of first
appearance, after those in `acc`. -/
def distOk {V : Type} (mk : Int → ZPy V) : List Int → List Int → List Int
  | acc, [] => acc
  | acc, y :: ys =>
    match mk y with
    | .ok _ => if y ∈ acc then distOk mk acc ys else distOk mk (acc ++ [y]) ys
    | .error _ => distOk mk acc ys

end PyLean.Datetime.Zone.Inst
