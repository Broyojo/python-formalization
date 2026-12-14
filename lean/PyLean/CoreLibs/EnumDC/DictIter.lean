import PyLean.DictSet.DictOps
import PyLean.CoreLibs.EnumDC.EnumMember

/-!
Iterating a dict while Python code runs between the steps (CPython 3.15.2, `Objects/dictobject.c`), for the loops of
`Lib/dataclasses.py` over `d.values()`, `d.items()`, `cls.__dict__.values()` and `cls.__dict__.items()`.

The dict and its iterator are those of `PyLean.DictSet`, reused as they are:
- `DictSet.PyDict`: `ma_used` and the table, `dk_entries[0 .. dk_nentries)` with a deleted slot as `none` (key and value
  NULL, `delitem_common` :2882-2923), in either form (combined, or shared keys with a values array).
- `DictSet.DictIter`, `DictSet.dictiterNew` (`dictiter_new`, :5575-5614): `di_used = len = ma_used`, `di_pos = 0`.
- `DictSet.dictiterNext` (`dictiter_iternextkey_lock_held` :5670-5735, `dictiter_iternextvalue_lock_held` :5795-5858,
  `dictiter_iternextitem_lock_held` :5916-5990, with their callers): `di_used != ma_used` is
  `RuntimeError('dictionary changed size during iteration')` and makes `di_used = -1` (sticky); deleted slots are
  skipped; past `dk_nentries` the iterator ends (`di_dict = NULL`); a live entry found when `len == 0` is
  `RuntimeError('dictionary keys changed during iteration')`; otherwise `di_pos = i + 1`, `len -= 1`. The key, value
  and item iterators differ only in what they hand back, so a step here gives the pair.
- The operations that change a dict, for the difftest universes: `DictSet.dictSetItem` (`insertdict`: a new key is
  appended to `dk_entries`, after `insertion_resize` compacts the live entries into a table of
  `calculate_log2_keysize(3 * ma_used)` when `dk_usable` is spent; an existing key keeps its slot), `DictSet.dictDelItem`
  (`delitem_common`: the slot becomes `none`, `dk_usable` is not given back), `dict.clear()` (`Py_EMPTY_KEYS`).

`d.values()`/`d.items()` of an exact dict make a view without running code, and `iter()` of the view is `dictiter_new`
over the dict (`dictvalues_iter` :7141-7148, `dictitems_iter` :7029-7036). `cls.__dict__` is a `mappingproxy` whose
`values()`/`items()` call the class dict's own (`mappingproxy_values`/`mappingproxy_items`, Objects/descrobject.c:
1138-1149), so the iterator runs over the class dict itself. A `for` loop, a list comprehension and a generator
expression all take `iter()` once and then `next()` per item.

Each step reads the dict from the state of that moment (`tab s`): the attribute lookups, `__eq__`, properties and
metaclass hooks run between two steps are Python code that may have changed it.

Scope, stated once:
- The iterator object itself is unreachable from Python code (it sits on the frame's stack, or in a generator's frame;
  frame introspection is out of scope), so what it holds after an exception or after the end is not kept: the loop
  stops there. The sticky `di_used = -1` is therefore never observed by these loops.
- An exact dict stays an exact dict (`__class__` cannot be assigned on a `dict`), so `tab` gives `none` only for an
  object that was not one when the loop started; a step over `none` ends the loop and is never reached.
- The class `__dict__` and the dict `fields = {}` of `_process_class` are combined tables (class namespaces are never
  split; only instance dicts share keys); the iterator step covers both forms regardless.
- Running out of memory (the item iterator's tuple, a resize) is out of scope.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ K V : Type}

/-- `next(it)` on a dict iterator `it` over the dict `tab` holds now: `none` for the end, the pair and the advanced
iterator for an item; the iterator's exceptions go out with the state unchanged. -/
def dictNextS (tab : σ → Option (DictSet.PyDict K V)) (it : DictSet.DictIter) :
    PyS σ (Option ((K × V) × DictSet.DictIter)) := fun s =>
  match tab s with
  | none => .ok none s
  | some d =>
    match DictSet.dictiterNext d it with
    | (.error e, _) => .error e s
    | (.ok none, _) => .ok none s
    | (.ok (some kv), it') => .ok (some (kv, it')) s

/-- A new forward iterator over the dict `d` (any of the three flavours: they share `dictiter_new` and step alike). -/
def dictIterOf (d : DictSet.PyDict K V) : DictSet.DictIter := DictSet.dictiterNew d .value false

/-- The fuel of a loop over a dict iterator: what `len` has left. A step that hands back an item takes one from `len`
(and is refused at `len == 0`), so this many items are the most a loop can see; the step after the last one ends the
loop or raises without consuming fuel. -/
def dictFuel (it : DictSet.DictIter) : Nat := it.len.toNat

/-- Where a loop over `values()` takes its values: a dict iterator over the exact dict `tab` holds (read at every step),
or the values already collected from another object's `values()` (its iteration run to its end first). -/
inductive VSrc (σ K V : Type) where
  | dict (tab : σ → Option (DictSet.PyDict K V)) (it : DictSet.DictIter)
  | list (xs : List V)

/-- One step of a `VSrc`. -/
def VSrc.next : VSrc σ K V → PyS σ (Option (V × VSrc σ K V))
  | .dict tab it => fun s =>
    match dictNextS tab it s with
    | .error e s1 => .error e s1
    | .ok none s1 => .ok none s1
    | .ok (some (kv, it')) s1 => .ok (some (kv.2, .dict tab it')) s1
  | .list [] => pure none
  | .list (x :: xs) => pure (some (x, .list xs))

/-- The fuel of a loop over a `VSrc`. -/
def VSrc.fuel : VSrc σ K V → Nat
  | .dict _ it => dictFuel it
  | .list xs => xs.length

/-! ### What a step does -/

/-- A step reads the dict the state holds at that moment and is exactly `dictiter_iternext*` on it; the size check
comes first, a deleted slot is skipped, a live entry at `len == 0` is the second `RuntimeError`. -/
def DictStep : Prop :=
  ∀ (σ K V : Type) (tab : σ → Option (DictSet.PyDict K V)) (it : DictSet.DictIter) (s : σ) (d : DictSet.PyDict K V),
    tab s = some d →
    -- the step is `dictiter_iternext*` on the dict of the moment
    (dictNextS tab it s =
      match DictSet.dictiterNext d it with
      | (.error e, _) => .error e s
      | (.ok none, _) => .ok none s
      | (.ok (some kv), it') => .ok (some (kv, it')) s) ∧
    -- a size change since `iter()`
    (it.alive = true → it.rev = false → it.used ≠ (d.used : Int) →
      dictNextS tab it s = .error (DictSet.runtimeError "dictionary changed size during iteration") s) ∧
    -- an exhausted iterator stays exhausted
    (it.alive = false → dictNextS tab it s = .ok none s) ∧
    -- on a combined table: skip deleted slots from `di_pos`; past the end, the end; a live entry when `len == 0` is
    -- the `RuntimeError`, else the entry, `di_pos` after it, one less `len`
    (∀ (k : DictSet.Keys K V), d.body = .combined k → it.alive = true → it.rev = false → it.used = (d.used : Int) →
      dictNextS tab it s =
        match DictSet.scanFrom (k.entries.drop it.pos.toNat) it.pos.toNat with
        | none => .ok none s
        | some (j, e) =>
          if it.len = 0 then .error (DictSet.runtimeError "dictionary keys changed during iteration") s
          else .ok (some ((e.key, e.value), { it with pos := (j : Int) + 1, len := it.len - 1 })) s)

theorem dictStep_proven : DictStep := by
  intro σ K V tab it s d hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [dictNextS, hd]
  · intro ha hr hu
    have hu' : (it.used != (d.used : Int)) = true := by simpa using hu
    simp [dictNextS, hd, DictSet.dictiterNext, hr, DictSet.dictiterNextForward, ha, hu']
  · intro ha
    by_cases hr : it.rev = true
    · simp [dictNextS, hd, DictSet.dictiterNext, hr, DictSet.dictiterNextReverse, ha]
    · simp [dictNextS, hd, DictSet.dictiterNext, hr, DictSet.dictiterNextForward, ha]
  · intro k hb ha hr hu
    simp only [dictNextS, hd, DictSet.dictiterNext, hr, DictSet.dictiterNextForward, ha, hu, hb]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
    cases DictSet.scanFrom (k.entries.drop it.pos.toNat) it.pos.toNat with
    | none => rfl
    | some p =>
      obtain ⟨j, e⟩ := p
      by_cases h0 : it.len = 0 <;> simp [h0]

/-- An item is handed back only when `len ≠ 0`, and takes one from it. -/
theorem dictiterNext_len (d : DictSet.PyDict K V) (it it' : DictSet.DictIter) (kv : K × V)
    (h : DictSet.dictiterNext d it = (.ok (some kv), it')) : it.len ≠ 0 ∧ it'.len = it.len - 1 := by
  unfold DictSet.dictiterNext DictSet.dictiterNextForward DictSet.dictiterNextReverse at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h; simp_all
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h; simp_all

/-- An item takes one from `len`, which never goes below `0`: a loop given `dictFuel it` never runs out. -/
theorem dictNextS_fuel (tab : σ → Option (DictSet.PyDict K V)) (it it' : DictSet.DictIter) (kv : K × V) (s s' : σ)
    (h0 : 0 ≤ it.len) (h : dictNextS tab it s = .ok (some (kv, it')) s') :
    0 ≤ it'.len ∧ dictFuel it = dictFuel it' + 1 := by
  unfold dictNextS at h
  cases ht : tab s with
  | none => rw [ht] at h; cases h
  | some d =>
    rw [ht] at h
    simp only at h
    cases hn : DictSet.dictiterNext d it with
    | mk r it2 =>
      rw [hn] at h
      cases r with
      | error e => cases h
      | ok o =>
        cases o with
        | none => cases h
        | some kv2 =>
          cases h
          have := dictiterNext_len d it _ _ hn
          unfold dictFuel
          omega

/-- A new iterator over a dict starts with `len = ma_used ≥ 0`. -/
theorem dictIterOf_len (d : DictSet.PyDict K V) : 0 ≤ (dictIterOf d).len ∧ dictFuel (dictIterOf d) = d.used := by
  simp [dictIterOf, DictSet.dictiterNew, dictFuel]

/-! ### `str`-keyed dicts for the difftest universes -/

/-- A hash for a key's text; any function of the text will do: it places entries in `dk_indices`, which iteration
never reads (the entries stay in insertion order whatever the hashes). Never `-1`. -/
def textHash (t : List Char) : Int := ((t.foldl (fun h c => (h * 1000003 + c.toNat) % 2305843009213693951) 7 : Nat) : Int)

/-- Exact `str` keys compared by their text: the protocol of the class namespaces and `fields` dicts of the difftests
(hashing and comparing exact `str`s runs no code). -/
def textProto (txt : K → List Char) : DictSet.Proto K (DictSet.PyDict K V) where
  hash k := .ok (textHash (txt k))
  isStr _ := true
  isStrLike _ := true
  strEq a b := txt a == txt b
  reprStr k := String.ofList (txt k)
  repr k := .ok (String.ofList (txt k))
  typeName _ := "str"
  eq a b := fun s => (.ok (txt a == txt b), s)

/-- `d[k] = v` (`PyDict_SetItem`). -/
def tPut [DecidableEq K] (txt : K → List Char) (k : K) (v : V) (d : DictSet.PyDict K V) : DictSet.PyDict K V :=
  (DictSet.dictSetItem (textProto txt) k v d).2

/-- `del d[k]` / `d.pop(k, None)` (`PyDict_DelItem`; an absent key leaves the dict as it is). -/
def tDel [DecidableEq K] (txt : K → List Char) (k : K) (d : DictSet.PyDict K V) : DictSet.PyDict K V :=
  (DictSet.dictDelItem (textProto txt) k d).2

/-- A new dict filled by `d[k] = v` in order (`{}` and then stores, or `dict(pairs)`). -/
def tOfItems [DecidableEq K] (txt : K → List Char) (items : List (K × V)) : DictSet.PyDict K V :=
  items.foldl (fun d p => tPut txt p.1 p.2 d) {}

/-- `d.get(k)` by text, for the difftest universes. -/
def tGet (txt : K → List Char) (d : DictSet.PyDict K V) (k : List Char) : Option V :=
  ((DictSet.dictItemsList d).find? (fun p => txt p.1 == k)).map (·.2)

end PyLean.CoreLibs.EnumDC
