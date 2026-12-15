import PyLean.UnicodeObj.CodecsPyIter

/-! Properties of `make_identity_dict` and `make_encoding_map` (Lib/codecs.py:1081-1110), over the
reviewed dict tables of `CoreLibs.EnumDC.DcHashTab` with fallible `__hash__` and `==` and no law
on them. -/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs
open PyLean.CoreLibs.EnumDC (hashIn dictLookup dictInsertEmpty dictInsertCombined dictInsertionResize dictResize
  dictSetItem DTab HDict)

variable {σ : Type}

/-! ## The dict steps in this slice's terms -/

theorem ofE_bind {α β : Type} (x : CoreLibs.EnumDC.PyS σ α) (f : α → CoreLibs.EnumDC.PyS σ β) (s : σ) :
    ofE (x >>= f) s = PyS.bind' (ofE x) (fun a => ofE (f a)) s := by
  cases hx : x s <;> simp [ofE, EStateM.run, bind, EStateM.bind, PyS.bind', hx]

theorem ofE_pure {α : Type} (a : α) (s : σ) : ofE (pure a : CoreLibs.EnumDC.PyS σ α) s = (s, .ok a) := rfl

theorem ofE_throw {α : Type} (e : PyExc) (s : σ) :
    ofE (throw e : CoreLibs.EnumDC.PyS σ α) s = (s, .error e) := rfl

/-- `dict_unhashable_type`'s text (Objects/dictobject.c:2442-2460). -/
def unhashableMsg (D : DOps σ) (k : Val) (e : PyExc) : PyExc :=
  .typeError (String.ofList ("cannot use '".toList ++ D.typeFQ k ++ "' as a dict key (".toList ++
    e.message.toList ++ ")".toList))

/-- What a dict store and a dict membership test are, step by step, and what they do to the items:
* the hash (`_PyObject_HashFast`) is `__hash__`; an exception of exactly the class `TypeError`
  becomes "cannot use 'T' as a dict key (<message>)", any other goes out unchanged;
* `d[k] = v`: the hash; a new `{}` gets one entry; otherwise the lookup (probing in CPython's
  order, each `stored == k` Python code that may raise), then the value of the entry found is
  replaced (its key object kept) or a new entry is appended; every exception stops the store with
  the state at that point;
* `k in d`: the hash; `False` for a new `{}`, without a compare; otherwise whether the lookup
  finds an entry;
* the items: one `(k, v)` for the first store, the found entry's value replaced, or `(k, v)`
  appended. -/
def DictSteps (D : DOps σ) : Prop :=
  (∀ k s, ofE (hashIn D "dict key" k) s =
    match ofE (D.hash k) s with
    | (s1, .ok h) => (s1, .ok h)
    | (s1, .error e) => (s1, .error (if e.className == "TypeError" then unhashableMsg D k e else e))) ∧
  (∀ (m : VDict) k v s, ofE (dictSetItem D m k v) s =
    match ofE (hashIn D "dict key" k) s with
    | (s1, .error e) => (s1, .error e)
    | (s1, .ok h) =>
      match m with
      | none => (s1, .ok (some (dictInsertEmpty D k h v)))
      | some t =>
        match ofE (dictLookup D t k h) s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok (some ix)) => (s2, .ok (some { t with ents := t.ents.modify ix fun e => (e.1, e.2.1, v) }))
        | (s2, .ok none) =>
          match dictInsertCombined D t h k v with
          | some t' => (s2, .ok (some t'))
          | none => (s2, .error .modelFuel)) ∧
  (∀ (m : VDict) k s, ofE (dictContainsK D m k) s =
    match ofE (hashIn D "dict key" k) s with
    | (s1, .error e) => (s1, .error e)
    | (s1, .ok h) =>
      match m with
      | none => (s1, .ok false)
      | some t =>
        match ofE (dictLookup D t k h) s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok ix) => (s2, .ok ix.isSome)) ∧
  (∀ k h v, HDict.items (some (dictInsertEmpty D k h v)) = [(k, v)]) ∧
  (∀ (t : DTab Val) ix (v : Val), HDict.items (some { t with ents := t.ents.modify ix fun e => (e.1, e.2.1, v) }) =
    (HDict.items (some t)).modify ix fun p => (p.1, v)) ∧
  (∀ (t t' : DTab Val) h k v, dictInsertCombined D t h k v = some t' →
    HDict.items (some t') = HDict.items (some t) ++ [(k, v)])

theorem resize_ents (t t' : DTab Val) (u : Bool) (h : dictInsertionResize t u = some t') : t'.ents = t.ents := by
  unfold dictInsertionResize dictResize at h
  cases hb : CoreLibs.EnumDC.dictBuildIndices (CoreLibs.EnumDC.calcLog2Keysize (t.ents.length * 3)) t.ents with
  | none => simp [hb] at h
  | some idx => simp [hb] at h; subst h; rfl

theorem insertCombined_ents (D : DOps σ) (t t' : DTab Val) (h : Int) (k v : Val)
    (hc : dictInsertCombined D t h k v = some t') : t'.ents = t.ents ++ [(k, h, v)] := by
  have fin : ∀ t2 : DTab Val, t2.ents = t.ents →
      (CoreLibs.EnumDC.dictFindEmpty t2.idx t2.mask (2 ^ t2.log2 + 14) (DictSet.toU64 h &&& t2.mask)
        (DictSet.toU64 h)).bind (fun pos => some (⟨t2.log2, t2.unicode, t2.idx.set pos (some t2.ents.length), t2.ents ++ [(k, h, v)], t2.usable - 1⟩ : DTab Val)) = some t' →
      t'.ents = t.ents ++ [(k, h, v)] := by
    intro t2 he hp
    cases hf : CoreLibs.EnumDC.dictFindEmpty t2.idx t2.mask (2 ^ t2.log2 + 14) (DictSet.toU64 h &&& t2.mask)
        (DictSet.toU64 h) with
    | none => simp [hf] at hp
    | some pos => simp [hf] at hp; subst hp; simp [he]
  unfold dictInsertCombined at hc
  simp only at hc
  split at hc
  · cases h1 : dictInsertionResize t false with
    | none => simp [h1] at hc
    | some t1 =>
      have e1 := resize_ents t t1 false h1
      simp only [h1, Option.bind_eq_bind, Option.bind_some, bind] at hc
      split at hc
      · cases h2 : dictInsertionResize t1 true with
        | none => simp [h2, Option.bind] at hc
        | some t2 =>
          simp only [h2, Option.bind] at hc
          exact fin t2 (by rw [resize_ents t1 t2 true h2, e1]) hc
      · exact fin t1 e1 hc
  · simp only [pure, Option.bind_eq_bind, Option.bind_some, bind] at hc
    split at hc
    · cases h2 : dictInsertionResize t true with
      | none => simp [h2, Option.bind] at hc
      | some t2 =>
        simp only [h2, Option.bind] at hc
        exact fin t2 (resize_ents t t2 true h2) hc
    · exact fin t rfl hc

/-- `tryCatch` of the dict model: the handler runs on the state the failure left. -/
theorem tryCatch_run {α : Type} (x : CoreLibs.EnumDC.PyS σ α) (f : PyExc → CoreLibs.EnumDC.PyS σ α) (s : σ) :
    (tryCatch x f : CoreLibs.EnumDC.PyS σ α) s =
      match x s with
      | .ok a s1 => .ok a s1
      | .error e s1 => f e s1 := by
  cases hx : x s <;>
    simp [tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, EStateM.tryCatch, hx] <;> rfl

theorem items_modify (l : List (Val × Int × Val)) (v : Val) :
    ∀ ix, (l.modify ix fun e => (e.1, e.2.1, v)).map (fun e => (e.1, e.2.2)) =
      (l.map fun e => (e.1, e.2.2)).modify ix fun p => (p.1, v) := by
  induction l with
  | nil => intro ix; simp
  | cons e l ih =>
    intro ix
    cases ix with
    | zero => simp
    | succ n => simp [ih n]

theorem dictSteps_proven (D : DOps σ) : DictSteps D := by
  refine ⟨fun k s => ?_, fun m k v s => ?_, fun m k s => ?_, fun k h v => ?_, fun t ix v => ?_,
    fun t t' h k v hc => ?_⟩
  · simp only [hashIn, ofE, EStateM.run, tryCatch_run, unhashableMsg]
    cases hx : D.hash k s with
    | ok a s1 => rfl
    | error e s1 =>
      by_cases ht : e.className == "TypeError"
      · simp only [ht, ite_true]; rfl
      · simp only [ht, ite_false, Bool.false_eq_true]; rfl
  · unfold dictSetItem
    rw [ofE_bind]
    simp only [PyS.bind']
    generalize ofE (hashIn D "dict key" k) s = r
    rcases r with ⟨s1, e | h⟩
    · rfl
    · cases m with
      | none => rfl
      | some t =>
        simp only
        rw [ofE_bind]
        simp only [PyS.bind']
        generalize ofE (dictLookup D t k h) s1 = r
        rcases r with ⟨s2, e | (_ | ix)⟩
        · rfl
        · simp only
          cases dictInsertCombined D t h k v <;> rfl
        · rfl
  · unfold dictContainsK
    rw [ofE_bind]
    simp only [PyS.bind']
    generalize ofE (hashIn D "dict key" k) s = r
    rcases r with ⟨s1, e | h⟩
    · rfl
    · cases m with
      | none => rfl
      | some t =>
        simp only
        rw [ofE_bind]
        simp only [PyS.bind']
        generalize ofE (dictLookup D t k h) s1 = r
        rcases r with ⟨s2, e | ix⟩ <;> rfl
  · simp [HDict.items, dictInsertEmpty]
  · simp only [HDict.items]
    exact items_modify t.ents v ix
  · simp only [HDict.items]
    rw [insertCombined_ents D t t' h k v hc]
    simp

/-! ## make_identity_dict -/

/-- **make_identity_dict is `GET_ITER`, then `MAP_ADD i: i` for each item until the iterator ends.**
For every world, every `__hash__`/`==` (Python code, fallible, with effects, no law assumed), every
`rng` and state: `iter(rng)` runs first and its exception is the result; then each step calls
`next`: an exception from it is the result, `StopIteration` gives the dict built so far, and an item
`x` is stored as `d[x] = x`, which is the `DictSteps` store (the hash, then on a non-empty dict the
lookup with its `==` calls, then the found entry's value replaced, its key kept, or `(x, x)`
appended), its exception the result with the state it left; the state threads through every step,
so an `__eq__` or `__hash__` that changes it changes what later steps see. `fuel` bounds the items,
a model artifact (`modelFuel`). -/
def IdentityDictSpec : Prop :=
  ∀ (σ : Type) (H : Hooks σ) (D : DOps σ),
    DictSteps D ∧
    (∀ fuel rng s, makeIdentityDict H D fuel rng s =
      match iterV H rng s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok it) => identityLoop H D fuel it none s1) ∧
    (∀ it m s, identityLoop H D 0 it m s = (s, .error .modelFuel)) ∧
    (∀ f it m s, identityLoop H D (f + 1) it m s =
      match nextI H it s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok none) => (s1, .ok m)
      | (s1, .ok (some (x, it'))) =>
        match ofE (dictSetItem D m x x) s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok m') => identityLoop H D f it' m' s2)

theorem identityDictSpec_proven : IdentityDictSpec := by
  intro σ H D
  refine ⟨dictSteps_proven D, fun fuel rng s => ?_, fun it m s => rfl, fun f it m s => ?_⟩
  · simp only [makeIdentityDict, PyS.bind_eq, PyS.bind']
    generalize iterV H rng s = r
    rcases r with ⟨s1, e | it⟩ <;> rfl
  · simp only [identityLoop, PyS.bind_eq, PyS.bind']
    generalize nextI H it s = r
    rcases r with ⟨s1, e | (_ | ⟨x, it'⟩)⟩
    · rfl
    · rfl
    · simp only [PyS.bind_eq, PyS.bind']
      generalize ofE (dictSetItem D m x x) s1 = r
      rcases r with ⟨s2, e | m'⟩ <;> rfl

/-! ## make_encoding_map -/

/-- **make_encoding_map is `items()`, `GET_ITER`, then for each pair a membership test and a store.**
For every world, every `__hash__`/`==` (fallible, with effects, no law assumed), every
`decoding_map` and state: `decoding_map.items()` runs first, then `iter()` of its result, each
exception being the result; each step calls `next` (an exception is the result, `StopIteration`
gives the dict so far), unpacks the item into `k, v` (its exception is the result), runs `v in m`
(the `DictSteps` membership test: its own hash and lookup, whose exceptions are the result), and
then a second, separate store `m[v] = k` when `v` was absent or `m[v] = None` when it was present
(the `DictSteps` store: hash and lookup again, then the value replaced or the pair appended), the
state threading through all of them. `fuel` bounds the items, a model artifact. -/
def EncodingMapSpec : Prop :=
  ∀ (σ : Type) (H : Hooks σ) (D : DOps σ),
    DictSteps D ∧
    (∀ fuel dm s, makeEncodingMap H D fuel dm s =
      match H.method dm "items" [] s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok items) =>
        match iterV H items s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok it) => encMapLoop H D fuel it none s2) ∧
    (∀ it m s, encMapLoop H D 0 it m s = (s, .error .modelFuel)) ∧
    (∀ f it m s, encMapLoop H D (f + 1) it m s =
      match nextI H it s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok none) => (s1, .ok m)
      | (s1, .ok (some (kv, it'))) =>
        match unpack2 H kv s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok (k, v)) =>
          match ofE (dictContainsK D m v) s2 with
          | (s3, .error e) => (s3, .error e)
          | (s3, .ok present) =>
            match ofE (dictSetItem D m v (if present then .none else k)) s3 with
            | (s4, .error e) => (s4, .error e)
            | (s4, .ok m') => encMapLoop H D f it' m' s4)

theorem encodingMapSpec_proven : EncodingMapSpec := by
  intro σ H D
  refine ⟨dictSteps_proven D, fun fuel dm s => ?_, fun it m s => rfl, fun f it m s => ?_⟩
  · simp only [makeEncodingMap, PyS.bind_eq, PyS.bind']
    generalize H.method dm "items" [] s = r
    rcases r with ⟨s1, e | items⟩
    · rfl
    · simp only
      generalize iterV H items s1 = r
      rcases r with ⟨s2, e | it⟩ <;> rfl
  · simp only [encMapLoop, PyS.bind_eq, PyS.bind']
    generalize nextI H it s = r
    rcases r with ⟨s1, e | (_ | ⟨kv, it'⟩)⟩
    · rfl
    · rfl
    · simp only [PyS.bind_eq, PyS.bind']
      generalize unpack2 H kv s1 = r
      rcases r with ⟨s2, e | ⟨k, v⟩⟩
      · rfl
      · simp only [PyS.bind_eq, PyS.bind']
        generalize ofE (dictContainsK D m v) s2 = r
        rcases r with ⟨s3, e | present⟩
        · rfl
        · cases present
          · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, PyS.bind_eq, PyS.bind']
            generalize ofE (dictSetItem D m v k) s3 = r
            rcases r with ⟨s4, e | m'⟩ <;> rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, PyS.bind_eq, PyS.bind']
            generalize ofE (dictSetItem D m v .none) s3 = r
            rcases r with ⟨s4, e | m'⟩ <;> rfl

/-! ## Witnesses, each run on CPython 3.15.2 (`K` objects: `__hash__` 7, `__eq__` scripted) -/

/-- Hooks that only answer `items()` (the witnesses iterate exact tuples). -/
def witHooks (items : Val) : Hooks Nat where
  add _ _ := PyS.raise' .modelFuel
  index _ := PyS.raise' .modelFuel
  truth _ := PyS.raise' .modelFuel
  str _ := PyS.raise' .modelFuel
  slice _ _ := PyS.raise' .modelFuel
  item0 _ := PyS.raise' .modelFuel
  iter _ := PyS.raise' .modelFuel
  ownIter _ := false
  noIter _ := false
  next _ := PyS.raise' .modelFuel
  method _ _ _ := PyS.pure' items
  call _ _ _ := PyS.raise' .modelFuel

/-- Every object hashes to 7, an `int` to itself; the `n`-th `==` call answers `script[n]` (`none`:
raises `ValueError("cp eq")`); the state counts the `==` calls. -/
def witD (script : List (Option Bool)) : DOps Nat where
  hash v := fun n => match v with
    | .int i => .ok i n
    | _ => .ok 7 n
  eqB _ _ := fun n => match script[n]?.join with
    | some b => .ok b (n + 1)
    | none => .error (.valueError "cp eq") (n + 1)
  same := Val.is
  strOf v := match v with
    | .str s => some (s.map Char.ofNat)
    | _ => none
  typeFQ v := v.tpName.toList
  catchesTE e := e.className == "TypeError"
  setOf _ _ := none

/-- The object `K<n>`. -/
def kObj (n : Nat) : Val := .obj n "K"

/-- A value's witness label: `K<n>` is `n`, the `int` `i` is `1000 + i`. -/
def witId : Val → Nat
  | .obj n _ => n
  | .int i => 1000 + i.toNat
  | _ => 0

/-- The items of a successful result, labelled; `none` for an exception. -/
def witItems : Py VDict → Option (List (Nat × Nat))
  | .ok d => some (d.items.map fun p => (witId p.1, witId p.2))
  | .error _ => none

/-- The exception of a failed result. -/
def witExc : Py VDict → Option PyExc
  | .ok _ => none
  | .error e => some e

/-- `==` not transitive (`K1 == K2`, then `K1 != K3`): `make_identity_dict([K1, K2, K3])` is
`{K1: K2, K3: K3}` on 3.15.2, two `==` calls; no equivalence is needed for the result. -/
theorem identityDict_nontransitive :
    (fun r : Nat × Py VDict => (r.1, witItems r.2))
      (makeIdentityDict (witHooks .none) (witD [some true, some false]) 10
        (.tuple 0 [kObj 1, kObj 2, kObj 3] true) 0) = (2, some [(1, 2), (3, 3)]) := by
  decide +kernel

/-- A raising `==` is not "unequal": `make_identity_dict([K1, K2])` with `K1.__eq__` raising raises
`ValueError('cp eq')` on 3.15.2 after one call. -/
theorem identityDict_eqRaises :
    (fun r : Nat × Py VDict => (r.1, witExc r.2))
      (makeIdentityDict (witHooks .none) (witD [none]) 10 (.tuple 0 [kObj 1, kObj 2] true) 0) =
      (1, some (.valueError "cp eq")) := by
  decide +kernel

/-- `v in m` and `m[v] = k` are two lookups: with `K1.__eq__` answering `False` then `True`,
`make_encoding_map({1: K1, 2: K2})` is `{K1: 2}` on 3.15.2 after two `==` calls (one lookup would give
`{K1: 1, K2: 2}`). -/
theorem encodingMap_twoLookups :
    (fun r : Nat × Py VDict => (r.1, witItems r.2))
      (makeEncodingMap (witHooks (.tuple 0 [.tuple 0 [.int 1, kObj 1] true, .tuple 0 [.int 2, kObj 2] true] true))
        (witD [some false, some true]) 10 (.obj 99 "dict") 0) = (2, some [(1, 1002)]) := by
  decide +kernel

/-- `v in m` finds `K1` (`True`), then the store's own `==` raises: `ValueError('cp eq')` after two
calls on 3.15.2. -/
theorem encodingMap_storeRaises :
    (fun r : Nat × Py VDict => (r.1, witExc r.2))
      (makeEncodingMap (witHooks (.tuple 0 [.tuple 0 [.int 1, kObj 1] true, .tuple 0 [.int 2, kObj 2] true] true))
        (witD [some true, none]) 10 (.obj 99 "dict") 0) = (2, some (.valueError "cp eq")) := by
  decide +kernel

end PyLean.UnicodeObj.CodecsPy
