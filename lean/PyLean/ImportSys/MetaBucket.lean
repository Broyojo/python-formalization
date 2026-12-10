import PyLean.ImportSys.MetaRest

/-!
`importlib.metadata._itertools.bucket` (`Lib/importlib/metadata/_itertools.py:78-171`, CPython
3.15.2) and `Distribution._prefer_valid` (`__init__.py:489-502`), which is built on it.

A `bucket` holds the iterator `self._it`, the key function `self._key`, the validator
`self._validator` and the cache `self._cache = defaultdict(deque)`. The cache is the state at a
lens `L` (so a callback that reads another bucket item, or advances one of its generators, is seen
by the code after it). Every lookup `self._cache[k]` of a missing key inserts `deque()` at the end
(`defaultdict.__missing__`), so a key looked up and never filled is still one of the keys
`__iter__` yields. The two generators (`_get_values`, `__iter__`) are lazy: their state (ready,
running, finished, and for `__iter__` its `dict_keys` iterator) is at a lens too, and a re-entrant
`next()` of a running one is `ValueError('generator already executing')`.

Scope (stated limits): the cache's keys are objects whose `__hash__`/`__eq__` run no user code
(`str`, `int`, `bool`, `None`, as the key functions here return), dict key equality being `K` (a
pure function: `True` and `1` are one key); the attributes `_it`, `_key`, `_validator` are not
reassigned by user code, and the class is not subclassed (`self[value]` is `__getitem__`).
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-- `defaultdict(deque)`: its keys in insertion order with their deques. -/
abbrev BCache (O : Type) := List (V O × List (V O))

/-- `self._cache[k]` (`defaultdict.__getitem__`): the deque of `k`; a missing key gets `deque()`
inserted at the end first (`__missing__`). -/
def bcGet (K : V O → V O → Bool) (c : BCache O) (k : V O) : BCache O × List (V O) :=
  match c.find? (fun p => K p.1 k) with
  | some (_, q) => (c, q)
  | none => (c ++ [(k, [])], [])

/-- The deque of the key `k` (present) replaced. -/
def bcSet (K : V O → V O → Bool) (c : BCache O) (k : V O) (q : List (V O)) : BCache O :=
  c.map (fun p => if K p.1 k then (p.1, q) else p)

/-- `self._validator(x)` and its truth: the default `lambda x: True` (`:118`, `none`) runs no user
code; a validator object is called, then its result's truth tested (each may raise). -/
def bkValid (d : D S O) (vf : Option (V O)) (x : V O) : R S O Bool :=
  match vf with
  | none => pure true
  | some f => do
    let r ← d.call f [x] []
    d.truth r

/-- `bucket(iterable, key, validator=None)`, `:114-118`: `self._it = iter(iterable)` (may raise),
`self._key = key`, `self._cache = defaultdict(deque)` (empty, at `L`), then
`self._validator = validator or (lambda x: True)`: the validator's truth (user `__bool__`, may
raise) decides; a false one (even a callable) is replaced by the default (`none`). The result:
the iterator and the validator kept. -/
def bkInit (d : D S O) (L : Lens S (BCache O)) (iterable validator : V O) : R S O (V O × Option (V O)) := do
  let it ← d.iter iterable
  wrL L []
  let vt ← d.truth validator
  pure (it, if vt then some validator else none)

/-- The inner `while True:` of `_get_values`, `:147-157`: `next(self._it)` (a `StopIteration`, or
the end, is `return`: `none`); `self._key(item)` (`kf`, may raise); `item_value == value` and its
truth (`eqTest`, may raise): equal yields the item; otherwise `self._validator(item_value)`
(`bkValid`) and if true `self._cache[item_value].append(item)` (the lookup inserting a missing
key), and the loop goes on. -/
def gvPull (d : D S O) (K : V O → V O → Bool) (L : Lens S (BCache O)) (it : V O)
    (kf : V O → R S O (V O)) (vf : Option (V O)) (value : V O) : Nat → R S O (Option (V O))
  | 0 => RE.raise fuelE
  | n + 1 => do
    match ← pyNext (d.next it) with
    | none => pure none
    | some item => do
      let iv ← kf item
      if ← eqTest d iv value then pure (some item)
      else do
        if ← bkValid d vf iv then do
          let c ← rdL L
          let (c1, q) := bcGet K c iv
          wrL L (bcSet K c1 iv (q ++ [item]))
        gvPull d K L it kf vf value n

/-- One run of `_get_values(value)`'s frame from the top of its `while True:` (`:139-157`) to the
next `yield` (`some`) or `return` (`none`); both `yield`s resume at the loop top. `self._cache
[value]` (inserting `deque()` if missing) and its truth (the deque's length, no user code); a
non-empty deque: `self._cache[value].popleft()` (a second lookup) yields its first item; an empty
one: the inner loop. -/
def gvStep (d : D S O) (K : V O → V O → Bool) (L : Lens S (BCache O)) (it : V O)
    (kf : V O → R S O (V O)) (vf : Option (V O)) (value : V O) (fuel : Nat) : R S O (Option (V O)) := do
  let c ← rdL L
  let (c1, q) := bcGet K c value
  wrL L c1
  match q with
  | _ :: _ => do
    let c2 ← rdL L
    let (c3, q2) := bcGet K c2 value
    match q2 with
    | y :: r2 => do
      wrL L (bcSet K c3 value r2)
      pure (some y)
    | [] => RE.raise (mkE "IndexError" "pop from an empty deque")
  | [] => gvPull d K L it kf vf value fuel

/-- `next()` of a generator whose frame state is at `G` (`gen_iternext`, `gen_send_ex2`,
`Objects/genobject.c`): running is `ValueError('generator already executing')`, nothing changed;
finished is the end; otherwise it runs (running) `body` to its next `yield` (suspended: ready, the
value returned) or `return` (finished, the end); an exception finishes it and propagates
(`pep479`: a `StopIteration` becomes `RuntimeError`). -/
def genNextL (G : Lens S GenSt) (body : R S O (Option (V O))) : R S O (Option (V O)) := do
  let g ← rdL G
  match g with
  | .running => RE.raise (mkE "ValueError" "generator already executing")
  | .done => pure none
  | .ready => do
    wrL G .running
    let r ← tryRL body
    match r with
    | .error e => do
      wrL G .done
      RE.raise (pep479 e)
    | .ok none => do
      wrL G .done
      pure none
    | .ok (some x) => do
      wrL G .ready
      pure (some x)

/-- `next()` of the generator `bucket._get_values(value)` (`:133-157`) at `G`. -/
def gvNext (d : D S O) (K : V O → V O → Bool) (L : Lens S (BCache O)) (G : Lens S GenSt) (it : V O)
    (kf : V O → R S O (V O)) (vf : Option (V O)) (value : V O) (fuel : Nat) : R S O (Option (V O)) :=
  genNextL G (gvStep d K L it kf vf value fuel)

/-- `bucket.__getitem__(value)`, `:167-171`: `self._validator(value)` (`bkValid`); false is
`iter(())` (`false`); true is a new generator `self._get_values(value)` (`true`), created at `G`
(ready) and not run. -/
def bkGetitem (d : D S O) (G : Lens S GenSt) (vf : Option (V O)) (value : V O) : R S O Bool := do
  if ← bkValid d vf value then do
    wrL G .ready
    pure true
  else pure false

/-- `bucket.__contains__(value)`, `:120-131`: `self._validator(value)` false is `False` (nothing
else run); then `next(self[value])` under `except StopIteration`: `__getitem__` (the validator
called again: false gives `iter(())`, whose `next` raises `StopIteration`), else the first
`next()` of the fresh generator (no other reference to it exists, so it is ready): its `return`
makes `next()` raise `StopIteration`, its exception propagates (`pep479`). A `StopIteration`
from anywhere in `next(self[value])` (also the second validator call) is `False`. Else
`self._cache[value].appendleft(item)` (the item put back at the front) and `True`. -/
def bkContains (d : D S O) (K : V O → V O → Bool) (L : Lens S (BCache O)) (it : V O)
    (kf : V O → R S O (V O)) (vf : Option (V O)) (value : V O) (fuel : Nat) : R S O Bool := do
  if !(← bkValid d vf value) then pure false
  else do
    let r ← catchC "StopIteration" (do
        if ← bkValid d vf value then do
          match ← tryRL (gvStep d K L it kf vf value fuel) with
          | .error e => RE.raise (pep479 e)
          | .ok none => RE.raise (mkE0 "StopIteration")
          | .ok (some x) => pure (some x)
        else RE.raise (mkE0 "StopIteration"))
      (fun _ => pure none)
    match r with
    | none => pure false
    | some item => do
      let c ← rdL L
      let (c1, q) := bcGet K c value
      wrL L (bcSet K c1 value (item :: q))
      pure true

/-- The `dict_keys` iterator over `self._cache` (`dictiter_iternextkey_lock_held`,
`Objects/dictobject.c:5671-5735`): the size at creation (`di_used`), the position, the count
left (`len`). -/
structure KIt where
  used : Nat
  pos : Nat
  len : Nat

/-- Its `next` on the live cache: a size different from `di_used` is
`RuntimeError('dictionary changed size during iteration')` (`:5681-5686`); past the last entry it
is exhausted (`:5699-5707`; the cache never deletes, so no entry is skipped); an entry found with
`len` 0 is `RuntimeError('dictionary keys changed during iteration')` (`:5722-5726`); else the key
(`:5727-5729`). -/
def kitNext (c : BCache O) (k : KIt) : Except (PE O) (Option (V O × KIt)) :=
  if k.used ≠ c.length then .error (mkE "RuntimeError" "dictionary changed size during iteration")
  else match c[k.pos]? with
    | none => .ok none
    | some (key, _) =>
      if k.len = 0 then .error (mkE "RuntimeError" "dictionary keys changed during iteration")
      else .ok (some (key, { k with pos := k.pos + 1, len := k.len - 1 }))

/-- The `for item in self._it:` loop of `__iter__` (`:160-163`) on the iterator `GET_ITER` gave:
its `next` (a `StopIteration` or the end stops it, `FOR_ITER`), `self._key(item)`, the validator,
and if true `self._cache[item_value].append(item)`. -/
def bkFill (d : D S O) (K : V O → V O → Bool) (L : Lens S (BCache O)) (kf : V O → R S O (V O))
    (vf : Option (V O)) (it2 : V O) : Nat → R S O Unit
  | 0 => RE.raise fuelE
  | n + 1 => do
    match ← pyNext (d.next it2) with
    | none => pure ()
    | some item => do
      let iv ← kf item
      if ← bkValid d vf iv then do
        let c ← rdL L
        let (c1, q) := bcGet K c iv
        wrL L (bcSet K c1 iv (q ++ [item]))
      bkFill d K L kf vf it2 n

/-- The frame of the generator `bucket.__iter__()` (`:159-165`): the generator state and, once the
`yield from` started, its `dict_keys` iterator. -/
structure BIt where
  gen : GenSt
  keys : Option KIt := none

/-- `next()` of the generator `bucket.__iter__()` at `H`: running is `ValueError('generator
already executing')`; finished is the end; at the first `next()` the body runs (running):
`iter(self._it)` (`GET_ITER`, may raise), the whole `for` loop (`bkFill`), then `yield from
self._cache.keys()` creates the keys iterator (size and count taken now); each `next()` then
delegates to it: a key is yielded (ready), the end finishes the generator, an exception from the
loop or the keys iterator finishes it and propagates (`pep479`). -/
def bkIterNext (d : D S O) (K : V O → V O → Bool) (L : Lens S (BCache O)) (H : Lens S BIt)
    (it : V O) (kf : V O → R S O (V O)) (vf : Option (V O)) (fuel : Nat) : R S O (Option (V O)) := do
  let b ← rdL H
  match b.gen with
  | .running => RE.raise (mkE "ValueError" "generator already executing")
  | .done => pure none
  | .ready => do
    wrL H { b with gen := .running }
    let r ← tryRL (do
      let k ← match b.keys with
        | some k => pure k
        | none => do
          let it2 ← d.iter it
          bkFill d K L kf vf it2 fuel
          let c ← rdL L
          pure { used := c.length, pos := 0, len := c.length }
      let c ← rdL L
      match kitNext c k with
      | .error e => RE.raise e
      | .ok none => pure none
      | .ok (some (key, k1)) => pure (some (key, k1)))
    match r with
    | .error e => do
      wrL H { gen := .done, keys := none }
      RE.raise (pep479 e)
    | .ok none => do
      wrL H { gen := .done, keys := none }
      pure none
    | .ok (some (key, k1)) => do
      wrL H { gen := .ready, keys := some k1 }
      pure (some key)

/-! ### `Distribution._prefer_valid` -/

/-- `has_metadata = ExceptionTrap(MetadataNotFound).passes(operator.attrgetter('metadata'))`
(`__init__.py:497-499`) called on `dist`: `passes`' wrapper (`_context.py:91-97` with
`_test=operator.not_`, `:99-118`) runs `attrgetter('metadata')(dist)`, i.e. `dist.metadata` (may
run any user code); a `MetadataNotFound` (or subclass) is trapped and gives `False`, no exception
`True`, any other exception propagates (`etRaises` with the `getattr` in place of the call). -/
def hasMetadata (d : D S O) (dist : V O) : R S O (V O) := do
  let trapped ← RE.catchIf (fun e => ["MetadataNotFound"].any e.isA)
    (do let _ ← d.getattr dist "metadata"; pure false) (fun _ => pure true)
  pure (.bool (!trapped))

/-- The state of the `itertools.chain(buckets[True], buckets[False])` `_prefer_valid` returns:
which of the two generators is active (`2`: both consumed). -/
abbrev PvChain := Nat

/-- `Distribution._prefer_valid(dists)`, `__init__.py:489-502`: `has_metadata` (no user code),
`bucket(dists, has_metadata)`: `bkInit` with `validator=None`, i.e. `iter(dists)` (may raise), the
empty cache, and `None or (lambda x: True)` (`None`'s truth runs no user code: the default
validator); then `buckets[True]` and `buckets[False]` (`__getitem__` with the default validator:
no call, two fresh generators at `G1`, `G2`) and `itertools.chain` over them (no user code; the
first active). Returns the bucket's iterator. -/
def preferValid (L : Lens S (BCache O)) (G1 G2 : Lens S GenSt) (C : Lens S PvChain)
    (d : D S O) (dists : V O) : R S O (V O) := do
  let it ← d.iter dists
  wrL L []
  let _ ← bkGetitem d G1 none (.bool true)
  let _ ← bkGetitem d G2 none (.bool false)
  wrL C 0
  pure it

/-- `next()` of that chain (`chain_next_lock_held`, `Modules/itertoolsmodule.c:1967-2003`): the
active generator's
`next()` (`gvNext` with key `has_metadata`, value `True` then `False`); an item is returned; a
`StopIteration` (or the end) moves to the next generator; another exception propagates, the
active one kept; both consumed: the end. -/
def pvNext (d : D S O) (K : V O → V O → Bool) (L : Lens S (BCache O)) (G1 G2 : Lens S GenSt)
    (C : Lens S PvChain) (it : V O) (fuel : Nat) : Nat → R S O (Option (V O))
  | 0 => RE.raise fuelE
  | n + 1 => do
    let k ← rdL C
    match k with
    | 0 => do
      match ← pyNext (gvNext d K L G1 it (hasMetadata d) none (.bool true) fuel) with
      | some x => pure (some x)
      | none => do wrL C 1; pvNext d K L G1 G2 C it fuel n
    | 1 => do
      match ← pyNext (gvNext d K L G2 it (hasMetadata d) none (.bool false) fuel) with
      | some x => pure (some x)
      | none => do wrL C 2; pvNext d K L G1 G2 C it fuel n
    | _ => pure none

end PyLean.ImportSys.Meta
