import PyLean.AsyncioFut.HModel

/-!
# Hashing, `==` and hash-table lookup for the tables of `Lib/asyncio/tasks.py` (CPython 3.15.2)

`_current_tasks` is a `dict`, `_eager_tasks` a `set`, `_scheduled_tasks` a `weakref.WeakSet`
(a `set` of weak references, `Lib/_weakrefset.py`), and `all_tasks` builds a new `set`. A lookup
in any of them hashes the key, then compares it with the stored entries whose stored hash is equal,
in probe order: identity first, then `PyObject_RichCompareBool(stored, key, Py_EQ)`
(`Objects/dictobject.c:1182-1207`, `Objects/setobject.c:138-165` and `:253-343`), whose
`do_richcompare` (`Objects/object.c:1049-1095`) tries `type(stored).__eq__(stored, key)`, then
the reflected `type(key).__eq__(key, stored)`, then identity, and whose result is converted by
`PyObject_IsTrue` unless it is a `bool` (`:1122-1146`). A `WeakSet` stores weak references:
comparing two live references compares the referents with `PyObject_RichCompare`, with **no**
identity shortcut (`Objects/weakrefobject.c:249-273`), and hashing one hashes the referent
(`:190-202`).

**Hashes.** `int`/`bool` (`long_hash`, `Objects/longobject.c:3673-3743`: the value modulo
`2**61 - 1` with its sign, `-1` becomes `-2`), `None` (`0xFCA86420`, `Objects/object.c:2312-2315`),
`tuple` (`Objects/tupleobject.c:372-413`) and `frozenset` (`Objects/setobject.c:953-1012`) are
computed; `str` and identity-hashed objects take `CW.hb`; `K(k)` (`V.ukey`) runs its user
`__hash__` (`CW.uh`, through `slot_tp_hash`, `Objects/typeobject.c:11004-11039`).

**Equality.** `int`/`bool` by value (`True == 1`), `str` by value, `set`/`frozenset` by contents
with the same rule, `tuple` item by item (`tuple_richcompare`, `Objects/tupleobject.c:738-788`,
each item through `PyObject_RichCompareBool`), bound methods by function and `self`
(`Objects/classobject.c:225-250`), `K(k)` by its user `__eq__` (`Ops.meth (.ukey k) .eq [other]`,
which may return any object, raise, or run any code), every other object by identity
(`object_richcompare`, `Objects/typeobject.c:7577-7588`).

**Lookup.** A lookup visits slots in its probe sequence (`set_do_lookup`/`set_add_entry_takeref`,
`Objects/setobject.c:221-249, 253-305`; `do_lookup`, `Objects/dictobject.c:1082-1121`) until it
reaches an empty slot. At each slot holding an entry it runs the entry comparison
(`set_compare_entry_lock_held`, `setobject.c:137-165`, inlined in `set_add_entry_takeref` at
`:277-296`; `compare_generic`, `dictobject.c:1182-1207`): a different stored hash skips the entry;
the same object is found (in the `dict`, identity is tested before the hash, `:1187`, which is the
same thing under scope (1) of `CW.uh`); for a `set`, two exact `str`s equal by value are found
without a call (`setobject.c:148-151`, the same answer as `str.__eq__`, which runs no user code);
otherwise `PyObject_RichCompareBool(stored, key)`, whose exception propagates, and whose true
result finds the entry. The probe sequence is the world's (`CW.pseq`): it may visit an entry
more than once, so a lookup may compare the same entry again (CPython does this at small hashes
too: ten keys of hash `0` fill slots `0`-`9` of a 32-slot set, and a lookup of an eleventh scans
`0`-`9` and then `1`-`10`), and the model runs the comparison at every visit. Because entries of
equal hash were stored along that same sequence, it visits every one of them before an empty slot;
`cands` makes that structural by appending the entries of equal hash that `pseq` did not name.

**Scope.** (1) A `K` is compared by its `__eq__` as a key or a tuple item; inside a `frozenset`
(whose `==` runs `set_issubset`'s lookups) elements compare without user code, so a `K` there
compares by identity. (2) `__eq__` called by a lookup does not insert into or delete from the
table being searched (it may do anything else, such as replace a `dict` value, which the
model follows): CPython then restarts the lookup or continues it over the changed table
(`table != so->table || entry->key != startkey`, `setobject.c:159-160, 294-295`; `DKIX_KEY_CHANGED`,
`dictobject.c:1198-1204, 1379-1380`), depending on a layout the model does not have. Without such
a change those tests never fire. (3) The probe and iteration orders are the world's (`CW.pseq`,
`CW.irank`); two entries for the same object (only in the `WeakSet`, for an object whose `__eq__`
is not reflexive) share one iteration rank and are told apart in `pseq` by their insertion order.
-/

namespace PyLean.AsyncioFut.H

/-! ## Orders -/

/-- Insert `x` before the first element ranked at or above it. -/
def insBy {α} (r : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if r x ≤ r y then x :: y :: ys else y :: insBy r x ys

/-- `l` ordered by the rank `r` (ties keep their order in `l`). -/
def sortBy {α} (r : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insBy r x (sortBy r xs)

theorem insBy_perm {α} (r : α → Nat) (x : α) (l : List α) : (insBy r x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insBy]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortBy_perm {α} (r : α → Nat) (l : List α) : (sortBy r l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insBy_perm r x _).trans (List.Perm.cons x ih)

@[simp] theorem sortBy_nil {α} (r : α → Nat) : sortBy r ([] : List α) = [] := rfl
@[simp] theorem sortBy_single {α} (r : α → Nat) (x : α) : sortBy r [x] = [x] := rfl

/-- `sortBy` of two elements. -/
theorem sortBy_two {α} (r : α → Nat) (x y : α) :
    sortBy r [x, y] = if r x ≤ r y then [x, y] else [y, x] := rfl

/-- `sortBy` of a list whose elements share one rank keeps it as is. -/
theorem sortBy_const {α} (r : α → Nat) (l : List α) (h : ∀ x ∈ l, ∀ y ∈ l, r x = r y) :
    sortBy r l = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h' : ∀ a ∈ xs, ∀ b ∈ xs, r a = r b := fun a ha b hb =>
      h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    simp only [sortBy, ih h']
    cases xs with
    | nil => rfl
    | cons y ys =>
      have := h x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp [insBy, this]

/-! ## Type facts -/

/-- `%T`: `type(o).__fully_qualified_name__` (the module is omitted for `builtins` and
`__main__`). -/
def qualTypeName (w : CW) (o : V) : String :=
  let m := typeModule w o
  if m = "builtins" ∨ m = "__main__" then typeName w o else m ++ "." ++ typeName w o

/-- `type(o).__hash__` is `None` for these objects (`hash(o)` raises `TypeError("unhashable
type: '...'")`): the name in that message. -/
def unhash1 : V → Option String
  | .set _ => some "set"
  | .ehctx .. | .tdctx .. => some "dict"
  | .stack _ => some "StackSummary"
  | .ctx _ => some "_contextvars.Context"
  | .lst _ => some "list"
  | _ => none

/-- `type(o)` supports weak references (`_PyType_SUPPORTS_WEAKREFS`). -/
def weakrefable : V → Bool
  | .afut _ | .cfut _ | .loop _ | .ucb _ | .duck _ | .coro _ | .gen _ | .set _ | .fset _ | .ctx _
  | .checkCancel .. | .callSetState .. | .setStateFn | .bound .. | .stack _ | .ukey _ | .awt _
  | .wrapAw .. | .frame .. | .timer _ | .srUnlessFn | .partialRW .. | .releaseWaiterFn | .onCompl _
  | .shInner _ | .shOuter _ | .shClear _ | .gDone _ | .rctsCb _ | .eagerFac _ | .aci _ | .o8 .. | .fobj _ => true
  | _ => false

def numV : V → Option Int
  | .int k => some k
  | .bool b => some (if b then 1 else 0)
  | _ => none

/-! ## `hash()` -/

def two64 : Nat := 2 ^ 64

/-- A `Py_hash_t` as a `Py_uhash_t`. -/
def u64 (x : Int) : Nat := (x % (two64 : Int)).toNat

/-- A `Py_uhash_t` as a `Py_hash_t`. -/
def s64 (x : Nat) : Int := if x < 2 ^ 63 then x else (x : Int) - two64

/-- `long_hash` (`Objects/longobject.c:3673-3743`): `|n|` modulo `2**61 - 1` with the sign of
`n`; `-1` becomes `-2`. -/
def hashInt (n : Int) : Int :=
  let r : Int := ((n.natAbs % (2 ^ 61 - 1) : Nat) : Int)
  let h := if n < 0 then -r else r
  if h = -1 then -2 else h

/-- `slot_tp_hash`'s conversion of the `int` `__hash__` returned (`Objects/typeobject.c:11026-11036`):
kept when it fits a `Py_ssize_t`, else `long_hash` of it; `-1` becomes `-2`. -/
def userHash (h : Int) : Int :=
  let x := if -2 ^ 63 ≤ h ∧ h < 2 ^ 63 then h else hashInt h
  if x = -1 then -2 else x

/-- `_shuffle_bits` (`Objects/setobject.c:953-956`). -/
def shuffleBits (h : Nat) : Nat := (((h ^^^ 89869747) ^^^ ((h <<< 16) % two64)) * 3644798167) % two64

/-- `frozenset_hash_impl` (`Objects/setobject.c:972-1012`) over the hashes of the members: the
null and dummy slots' contributions cancel (`:992-998`), so only the active entries count. -/
def fsetHash (hs : List Int) : Int :=
  let x := hs.foldl (fun acc h => acc ^^^ shuffleBits (u64 h)) 0
  let x := x ^^^ (((hs.length + 1) * 1927868237) % two64)
  let x := x ^^^ ((x >>> 11) ^^^ (x >>> 25))
  let x := (x * 69069 + 907133923) % two64
  let x := if x = two64 - 1 then 590923713 else x
  s64 x

def xxP1 : Nat := 11400714785074694791
def xxP2 : Nat := 14029467366897019727
def xxP5 : Nat := 2870177450012600261

/-- `tuple_hash` (`Objects/tupleobject.c:372-413`, the constants of
`Include/internal/pycore_tuple.h:66-69`) over the hashes of the items. -/
def tupHash (hs : List Int) : Int :=
  let acc := hs.foldl (fun acc h =>
    let acc := (acc + u64 h * xxP2) % two64
    let acc := ((acc <<< 31) % two64) ||| (acc >>> 33)
    (acc * xxP1) % two64) xxP5
  let acc := (acc + (hs.length ^^^ (xxP5 ^^^ 3527539))) % two64
  let acc := if acc = two64 - 1 then 1546275796 else acc
  s64 acc

/-- Why `hash(o)` failed: an unhashable type (the name in `unhashable type: '...'`), an exception
`__hash__` raised (class and message), a `__hash__` that returned a non-`int`, or model fuel. -/
inductive HErr where
  | unhash (s : String)
  | raised (c : ECls) (msg : String)
  | nonInt
  | fuel
  deriving Repr, DecidableEq, Inhabited

/-- `hash(o)` (`PyObject_Hash`). A tuple hashes its items in order and fails with the first
failure; a `frozenset`'s entries keep the hashes they were stored with (a recomputation, as
`__hash__` does not change). `n` bounds the nesting (model fuel). -/
def phash (w : CW) : Nat → V → Except HErr Int
  | 0, _ => .error .fuel
  | n + 1, v =>
    match v with
    | .none => .ok 4238894112
    | .bool b => .ok (if b then 1 else 0)
    | .int k => .ok (hashInt k)
    | .fset j => do
      let hs ← (w.sets j).mapM (phash w n)
      pure (fsetHash hs)
    | .tup4 a b c d => do
      let hs ← [a, b, c, d].mapM (phash w n)
      pure (tupHash hs)
    | .ukey k =>
      match w.uh k with
      | .ok h => .ok (userHash h)
      | .err c m => .error (.raised c m)
      | .nonInt => .error .nonInt
      | .of o => match phash w n o with
        | .ok h => .ok h
        | .error e => .error e
    | o => match unhash1 o with
      | some s => .error (.unhash s)
      | none => .ok (w.hb o)

def hashFuel : Nat := 64

/-- The hash of a `set`'s contents as a `frozenset` (`frozenset_hash_impl` applied to a `set`,
`Objects/setobject.c:2690-2697`). -/
def setContentsHash (w : CW) (xs : List V) : Except HErr Int := do
  let hs ← xs.mapM (phash w hashFuel)
  pure (fsetHash hs)

/-- Raise for a failed hash of a key of type `ty`: a `TypeError` is replaced by
`TypeError("cannot use '<ty>' as a <what> (<str(exc)>)")` (`dict_unhashable_type`,
`Objects/dictobject.c:2442-2460`; `set_unhashable_type`, `Objects/setobject.c:346-359`); any other
exception propagates. -/
def hashErr {α} (what ty : String) : HErr → M α
  | .unhash s => raiseNew .typeE s!"cannot use '{ty}' as a {what} (unhashable type: '{s}')"
  | .nonInt => raiseNew .typeE s!"cannot use '{ty}' as a {what} (__hash__ method should return an integer)"
  | .raised c m => if c = .typeE then raiseNew .typeE s!"cannot use '{ty}' as a {what} ({m})"
    else raiseNew c m
  | .fuel => fuel

/-- `_PyObject_HashFast(key)` for a table operation, with the error of `hashErr`. -/
def keyHash (what ty : String) (k : V) : M Int := do
  match phash (← getW) hashFuel k with
  | .ok h => pure h
  | .error e => hashErr what ty e

/-! ## `==` -/

/-- `set_richcompare`'s `==` (`Objects/setobject.c:2480-2497`) given the members' `==`: equal
sizes and every member of the first has an equal member in the second. -/
def setEqWith (eq : V → V → Option Bool) (xs ys : List V) : Option Bool := do
  if xs.length ≠ ys.length then pure false
  else
    let rs ← xs.mapM fun x => do
      let es ← ys.mapM fun y => eq y x
      pure (es.any id)
    pure (rs.all id)

/-- Python's `==` among objects whose `__eq__` runs no user code (the members of a `frozenset`,
scope (1)); `none` is model fuel. -/
def pureEq (w : CW) : Nat → V → V → Option Bool
  | 0, _, _ => none
  | n + 1, a, b =>
    match numV a, numV b with
    | some x, some y => some (x == y)
    | _, _ =>
      match a, b with
      | .str s, .str t => some (s == t)
      | .fset i, .fset j | .fset i, .set j | .set i, .fset j | .set i, .set j =>
        setEqWith (pureEq w n) (w.sets i) (w.sets j)
      | .tup4 a1 a2 a3 a4, .tup4 b1 b2 b3 b4 => do
        let r1 ← pureEq w n a1 b1
        let r2 ← pureEq w n a2 b2
        let r3 ← pureEq w n a3 b3
        let r4 ← pureEq w n a4 b4
        pure (r1 && r2 && r3 && r4)
      | a, b => some (a == b)

/-- `type(a).__eq__(a, b)` for the classes other than `K` and `tuple`: `NotImplemented` when
`b` is of a type it does not compare with (`long_richcompare`'s `CHECK_BINOP`,
`unicode_richcompare`, `set_richcompare`'s `PyAnySet_Check`, `method_richcompare`,
`object_richcompare`); `none` is model fuel. -/
def builtinEq (w : CW) (a b : V) : Option V :=
  match numV a with
  | some x => some (match numV b with
    | some y => .bool (x == y)
    | none => .notImpl)
  | none =>
    match a, b with
    | .str s, .str t => some (.bool (s == t))
    | .str _, _ => some .notImpl
    | .fset _, .fset _ | .fset _, .set _ | .set _, .fset _ | .set _, .set _ =>
      (pureEq w hashFuel a b).map .bool
    | .fset _, _ | .set _, _ => some .notImpl
    | .bound .., .bound .. => some (.bool (a == b))
    | .bound .., _ => some .notImpl
    | a, b => some (if a = b then .bool true else .notImpl)

section
variable (P : Ops)

/-- `tuple_richcompare`'s `==` (`Objects/tupleobject.c:764-780`): the items in order through
`PyObject_RichCompareBool` (`items`); the first unequal pair gives `False`; an exception
propagates. -/
def tupEq (items : V → V → M Bool) : List (V × V) → M V
  | [] => pure (.bool true)
  | (a, b) :: rest => do
    if ← items a b then tupEq items rest else pure (.bool false)

/-- `type(b)` is a proper subclass of `type(a)` with its own slot: `bool` under `int`, the only
subclass relation among the modelled classes (`do_richcompare`, `Objects/object.c:1055-1063`). -/
def subRev (a b : V) : Bool :=
  match a, b with
  | .int _, .bool _ => true
  | _, _ => false

/-- `type(a).__eq__(a, b)` (`tp_richcompare` slot), with `items` the item comparison of tuples. -/
def slotEqI (items : V → V → M Bool) (a b : V) : M V :=
  match a, b with
  | .ukey _, _ => P.meth a .eq [b]
  | .tup4 a1 a2 a3 a4, .tup4 b1 b2 b3 b4 => tupEq items [(a1, b1), (a2, b2), (a3, b3), (a4, b4)]
  | .tup4 .., _ => pure .notImpl
  | a, b => do
    match builtinEq (← getW) a b with
    | some r => pure r
    | none => fuel

/-- **`do_richcompare(a, b, Py_EQ)`** (`Objects/object.c:1049-1095`): the reflected slot first
when `type(b)` is a proper subclass of `type(a)`, then `type(a)`'s slot, then (unless already
tried) `type(b)`'s reflected slot; a result other than `NotImplemented` is returned; otherwise
`a is b`. -/
def richCmp (items : V → V → M Bool) (a b : V) : M V := do
  if subRev a b then
    let r ← slotEqI P items b a
    if r ≠ .notImpl then pure r
    else do
      let r ← slotEqI P items a b
      if r ≠ .notImpl then pure r else pure (.bool (a = b))
  else
    let r ← slotEqI P items a b
    if r ≠ .notImpl then pure r
    else do
      let r ← slotEqI P items b a
      if r ≠ .notImpl then pure r else pure (.bool (a = b))

/-- `PyObject_IsTrue` of a comparison result: a `bool` is read directly, anything else through
`bool()` (`Objects/object.c:1137-1144`). -/
def cmpTruth (r : V) : M Bool :=
  match r with
  | .bool x => pure x
  | r => P.truth r

/-- **`PyObject_RichCompareBool(a, b, Py_EQ)`** (`Objects/object.c:1122-1146`): `True` when `a is
b`, else `do_richcompare` and its truth. `n` bounds the nesting of tuples (model fuel). -/
def cmpBool : Nat → V → V → M Bool
  | 0, _, _ => fuel
  | n + 1, a, b =>
    if a = b then pure true
    else do cmpTruth P (← richCmp P (cmpBool n) a b)

def cmpFuel : Nat := 64

/-- The comparison of two live weak references in a `WeakSet`'s `set` (the outer
`PyObject_RichCompareBool` finds two distinct reference objects): `weakref_richcompare`
(`Objects/weakrefobject.c:249-273`) returns `PyObject_RichCompare(stored, key)` of the
referents, with no identity shortcut, and its truth is taken. -/
def weakCmp (a b : V) : M Bool := do
  cmpTruth P (← richCmp P (cmpBool P cmpFuel) a b)

end

/-! ## Lookup -/

/-- The entries (with their positions) of a table whose stored hash is `h`, in insertion order. -/
def eligOf {α} (w : CW) (key : α → V) (h : Int) (es : List α) : List (Nat × α) :=
  (es.zipIdx.map fun (e, i) => (i, e)).filter fun p => match phash w hashFuel (key p.2) with
    | .ok h' => h' == h
    | .error _ => false

/-- The entries the slots of the world's probe sequence hold, in visit order: `(v, n)` names the
`n`-th entry of equal hash whose key is `v`; a slot naming no such entry is skipped. -/
def hitsOf {α} (w : CW) (t : Tbl) (key : α → V) (h : Int) (es : List α) : List (Nat × α) :=
  (w.pseq t w.lay h).filterMap fun q => ((eligOf w key h es).filter fun p => decide (key p.2 = q.1))[q.2]?

/-- The entries (with their positions) of a table that a lookup of hash `h` compares, in order:
the slots of the world's probe sequence `pseq` (an entry of equal stored hash named `(v, n)`, the
`n`-th entry with key `v`; a slot naming no such entry is skipped, as an entry of different hash
is), then the entries of equal hash that sequence did not name, in insertion order. An entry may
occur more than once. -/
def cands {α} (w : CW) (t : Tbl) (key : α → V) (h : Int) (es : List α) : List (Nat × α) :=
  hitsOf w t key h es ++ (eligOf w key h es).filter fun p => !((hitsOf w t key h es).any fun r => r.1 == p.1)

/-- How many times a lookup of hash `h` in table `t` compares the `n`-th entry whose key is `v`,
when that entry has hash `h`: the times `pseq` names it, or once if it does not. -/
def visits (w : CW) (t : Tbl) (h : Int) (v : V) (n : Nat) : Nat :=
  let c := (w.pseq t w.lay h).count (v, n)
  if c = 0 then 1 else c

/-- Probe the candidates in order: the first one that is identical to `k` (when `ident`) or that
`cmp stored k` finds equal; an exception of `cmp` propagates. -/
def probe {α} (key : α → V) (ident : Bool) (cmp : V → V → M Bool) (k : V) :
    List (Nat × α) → M (Option (Nat × α))
  | [] => pure none
  | p :: ps => do
    if ident && key p.2 = k then pure (some p)
    else if ← cmp (key p.2) k then pure (some p)
    else probe key ident cmp k ps

end PyLean.AsyncioFut.H
