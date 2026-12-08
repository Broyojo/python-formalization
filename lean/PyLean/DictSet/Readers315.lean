import PyLean.DictSet.Split
import PyLean.DictSet.Frozen315

/-!
CPython 3.15.2, `Objects/dictobject.c`: `dict_unhashable_type` (:2441-2460), `dict.__contains__`
(`dict___contains___impl`, :4725-4737), `dict.clear` and its C entry points (`clear_lock_held`'s
wrappers `_PyDict_Clear_LockHeld`, `PyDict_Clear`, `dict_clear_impl`, :3126-3137, :4924-4929), and
`PyDict_Keys`, `PyDict_Values`, `PyDict_Items` (`keys_lock_held`, `values_lock_held`,
`items_lock_held`, :3811-3965).
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- `dict___contains___impl` (:4725-4737): `dict_contains`, whose `-1` is the exception (returned as
`NULL`) and whose `0`/`1` is `False`/`True`. -/
def dictContainsImpl315 (key : K) : DM K V Bool := fun mp =>
  match pyDictContains P key mp with
  | (.error e, s) => (.error e, s)
  | (.ok c, s) => (.ok (if c then true else false), s)

end

/-- `_PyDict_Clear_LockHeld` (:3126-3129): `clear_lock_held`. `isDict` is `PyDict_Check(op)`. -/
def pyDictClearLockHeld315 (isDict : Bool) (mp : PyDict K V) : PyDict K V :=
  dictClearChecked isDict mp

/-- `PyDict_Clear` (:3131-3137): `clear_lock_held` in a critical section. It returns nothing, so
something that is not a dict (a frozendict included) is left alone without an error. -/
def pyDictClear315 (isDict : Bool) (mp : PyDict K V) : PyDict K V :=
  dictClearChecked isDict mp

/-- `dict_clear_impl` (:4924-4929): `PyDict_Clear(self)`, then `None`. `self` is a dict: the method
descriptor refuses anything else before the body runs. -/
def dictClearImpl315 : DM K V Unit := fun mp => (.ok (), pyDictClear315 true mp)

/-- The `again:` loop and the walk of `keys_lock_held` (:3824-3846), `values_lock_held`
(:3873-3895) and `items_lock_held` (:3922-3958). `alloc n` is the allocation of the list of `n`
slots (`PyList_New(n)`, and for items the `n` tuples `PyTuple_New(2)` too): it may fail, its
exception the result, and the garbage collector it may start can run finalizers that change the
dict. If `ma_used` moved, the list is dropped and the loop starts over (:3829-3835). Then
`_PyDict_Next`, which calls nothing, fills the `n` slots with `pick` of each entry; a walk that does
not give exactly `n` entries would write past the list or leave `NULL` in it (the
`assert(j < n)`/`assert(j == n)` of a release build), which is `crash`. The C loop has no bound;
`fuel` is the model's. -/
def listAgain {α : Type} (alloc : Nat → DM K V Unit) (pick : K × V → α) : Nat → DM K V (List α)
  | 0 => M.unreachable
  | fuel + 1 => fun mp =>
    let n := mp.used
    match alloc n mp with
    | (.error e, s) => (.error e, s)
    | (.ok (), s) =>
      if n != s.used then listAgain alloc pick fuel s
      else
        let items := (dictItems s).map (fun e => pick (e.1, e.2.1))
        if items.length = n then (.ok items, s) else (.error (crash "dict list fill"), s)

/-- `keys_lock_held`/`values_lock_held`/`items_lock_held`: `dict == NULL || !PyAnyDict_Check(dict)`
is `PyErr_BadInternalCall()` (:3815-3818, :3864-3867, :3913-3916), then the loop. -/
def listLockHeld {α : Type} (isAny : Bool) (alloc : Nat → DM K V Unit) (pick : K × V → α)
    (fuel : Nat) : DM K V (List α) := fun mp =>
  if !isAny then (.error badInternalCall, mp) else listAgain alloc pick fuel mp

/-- The `for (i = 0; i < n; i++)` loop of `items_lock_held` (:3927-3934): `n` calls of
`PyTuple_New(2)`, each of which may fail and may start the garbage collector; the first failure is
the result (`Py_DECREF(v)` then drops the list and the tuples, which runs no Python code). -/
def tuplesNew (tupleNew : DM K V Unit) : Nat → DM K V Unit
  | 0 => fun mp => (.ok (), mp)
  | n + 1 => fun mp =>
    match tupleNew mp with
    | (.error e, s) => (.error e, s)
    | (.ok (), s) => tuplesNew tupleNew n s

/-- The allocations of one turn of `items_lock_held` (:3924-3934): `PyList_New(n)`, its failure the
result (:3925-3926), then the `n` tuples. -/
def itemsAlloc (listNew : Nat → DM K V Unit) (tupleNew : DM K V Unit) (n : Nat) : DM K V Unit :=
  fun mp =>
    match listNew n mp with
    | (.error e, s) => (.error e, s)
    | (.ok (), s) => tuplesNew tupleNew n s

/-- `keys_lock_held` (:3811-3847). `alloc n` is `PyList_New(n)` (:3824-3826). -/
def keysLockHeld315 (isAny : Bool) (alloc : Nat → DM K V Unit) (fuel : Nat) : DM K V (List K) :=
  listLockHeld isAny alloc Prod.fst fuel
/-- `values_lock_held` (:3860-3896). `alloc n` is `PyList_New(n)` (:3873-3875). -/
def valuesLockHeld315 (isAny : Bool) (alloc : Nat → DM K V Unit) (fuel : Nat) : DM K V (List V) :=
  listLockHeld isAny alloc Prod.snd fuel
/-- `items_lock_held` (:3908-3959). `listNew n` is `PyList_New(n)` and `tupleNew` one
`PyTuple_New(2)`. -/
def itemsLockHeld315 (isAny : Bool) (listNew : Nat → DM K V Unit) (tupleNew : DM K V Unit)
    (fuel : Nat) : DM K V (List (K × V)) :=
  listLockHeld isAny (itemsAlloc listNew tupleNew) id fuel

/-- `PyDict_Keys` (:3849-3857), `PyDict_Values` (:3898-3905), `PyDict_Items` (:3961-3970): the
critical section around the `_lock_held` body, a no-op in the GIL build. -/
def pyDictKeys315 (isAny : Bool) (alloc : Nat → DM K V Unit) (fuel : Nat) : DM K V (List K) :=
  keysLockHeld315 isAny alloc fuel
def pyDictValues315 (isAny : Bool) (alloc : Nat → DM K V Unit) (fuel : Nat) : DM K V (List V) :=
  valuesLockHeld315 isAny alloc fuel
def pyDictItems315 (isAny : Bool) (listNew : Nat → DM K V Unit) (tupleNew : DM K V Unit)
    (fuel : Nat) : DM K V (List (K × V)) :=
  itemsLockHeld315 isAny listNew tupleNew fuel

/-- An allocation that succeeds and runs no finalizer. -/
def quietAlloc : Nat → DM K V Unit := fun _ => pure ()
/-- A `PyTuple_New(2)` that succeeds and runs no finalizer. -/
def quietTuple : DM K V Unit := fun mp => (.ok (), mp)

/-! ### Theorems -/

/-- `dict_unhashable_type`, for every key protocol, dict or frozendict, key and exception: an
exception of exactly `TypeError` (`Py_IS_TYPE`, :2446) is replaced by `TypeError("cannot use '<type
of key>' as a dict key (<str of it>)")`, `frozendict key` for a frozendict (:2452-2457); any other,
a `TypeError` subclass included, passes unchanged (:2446-2449). Every entry point that hashes first
(`_PyObject_HashFast` then `dict_unhashable_type`) fails that way, in the state `__hash__` left.
Source: the 3.15 "What's New" (unhashable-key errors name the key's type); checked on 3.15.2:
`{}[[]]`, `frozendict()[[]]`, a `__hash__` raising a `TypeError` subclass or `ValueError`. -/
def UnhashableSpec : Prop :=
  ∀ (K V : Type) (P : Proto K (PyDict K V)) (frozen : Bool) (key : K),
    (∀ m, dictUnhashableType P frozen key (.typeError m) =
      .typeError ("cannot use '" ++ P.typeName key ++ "' as a " ++
        (if frozen then "frozendict" else "dict") ++ " key (" ++ m ++ ")")) ∧
    (∀ e, (∀ m, e ≠ .typeError m) → dictUnhashableType P frozen key e = e) ∧
    (∀ (mp : PyDict K V) e, P.hash key = .error e →
      hashKey P key mp = (.error (dictUnhashableType P (P.hashEff key mp).frozen key e), P.hashEff key mp))

theorem unhashableSpec_proven : UnhashableSpec := by
  intro K V P frozen key
  refine ⟨fun m => ?_, fun e he => ?_, fun mp e h => ?_⟩
  · cases frozen <;> rfl
  · cases e with
    | typeError m => exact absurd rfl (he m)
    | _ => rfl
  · simp [hashKey, h]

section Lemmas
variable [DecidableEq K] {P : Proto K (PyDict K V)} {hf : K → Int} {eqv : K → K → Bool}

/-- Lookup on a well-formed dict, combined or split, for an honest key: the list's answer, and an
index other than `DKIX_EMPTY` whenever the list holds the key. -/
theorem lookup_any (H : Honest P hf eqv) (d : PyDict K V)
    (hd : DictInv hf eqv P.isStr d ∨ SplitInv hf eqv P.isStr d) (key : K) :
    ∃ ix, dictLookup P key (hf key) d = (.ok (ix, assocGet eqv (dictAssoc d) key), d) ∧
      ((assocGet eqv (dictAssoc d) key).isSome = true → ix ≠ DKIX_EMPTY) := by
  rcases hd with hd | ⟨k, v, hb, w⟩
  · obtain ⟨ix, h1, _, h3⟩ := lookup_assoc H d hd key
    refine ⟨ix, h1, fun hs => ?_⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
    have := h3 x hx
    simp [DKIX_EMPTY]; try omega
  · rcases dichotomy (eqv := eqv) k key with ⟨ix, e, h1, h2⟩ | hno
    · refine ⟨(ix : Int), ?_, fun _ => by simp [DKIX_EMPTY]; try omega⟩
      rw [assocGet_split_found d k v hb w H key ix e h1 h2]
      exact lookupAux_split_found H d k v hb w.core w.kind key ix e h1 h2 255
    · refine ⟨DKIX_EMPTY, ?_, fun hs => ?_⟩
      · rw [assocGet_split_none d k v hb w key hno]
        exact lookupAux_split_missing H d k v hb w.core w.kind key hno 255
      · rw [assocGet_split_none d k v hb w key hno] at hs; simp at hs

/-- A full walk of a well-formed dict, combined or split, is its list. -/
theorem items_assoc {hf : K → Int} {eqv : K → K → Bool} {isStr : K → Bool} (d : PyDict K V)
    (hd : DictInv hf eqv isStr d ∨ SplitInv hf eqv isStr d) :
    (dictItems d).map (fun e => (e.1, e.2.1)) = dictAssoc d := by
  rcases hd with hd | ⟨k, v, hb, w⟩
  · obtain ⟨k, hb, _, _⟩ := hd.wf
    rw [dictItems_spec d k hb]
    simp [dictAssoc, hb, Keys.items, Function.comp_def]
  · rw [dictItems_split d k v hb w, dictAssoc_split d k v hb w]
    simp [live, Function.comp_def]

end Lemmas

/-- `d.__contains__(key)`, for every key protocol: a failing hash is `dict_unhashable_type`'s error in
the state `__hash__` left; a lookup that raises (an `__eq__` that raises, after changing the dict or
not) is that error in the state it left; and for an honest key on a well-formed dict, combined or
split (an instance `__dict__` included), the answer is whether the list holds the key, the dict
unchanged. Source: `dict.__contains__` docstring ("True if the dictionary has the specified key,
else False"). -/
def ContainsImplSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)),
    (∀ key (d : PyDict K V) e, P.hash key = .error e →
      dictContainsImpl315 P key d =
        (.error (dictUnhashableType P (P.hashEff key d).frozen key e), P.hashEff key d)) ∧
    (∀ key (d : PyDict K V) h s e s', hashKey P key d = (.ok h, s) → dictLookup P key h s = (.error e, s') →
      dictContainsImpl315 P key d = (.error e, s')) ∧
    (∀ hf eqv, Honest P hf eqv → ∀ d : PyDict K V,
      (DictInv hf eqv P.isStr d ∨ SplitInv hf eqv P.isStr d) → ∀ key,
        dictContainsImpl315 P key d = (.ok (assocGet eqv (dictAssoc d) key).isSome, d))

theorem containsImplSpec_proven : ContainsImplSpec := by
  intro K V _ P
  refine ⟨fun key d e h => ?_, fun key d h s e s' h1 h2 => ?_, fun hf eqv H d hd key => ?_⟩
  · have hk : hashKey P key d = (.error (dictUnhashableType P (P.hashEff key d).frozen key e),
        P.hashEff key d) := by simp [hashKey, h]
    simp only [dictContainsImpl315, pyDictContains, M.bind_err hk]
  · have : pyDictContains P key d = (.error e, s') := by
      simp only [pyDictContains, M.bind_ok h1, dictContainsKnownHash, M.bind_err h2]
    simp only [dictContainsImpl315, this]
  · obtain ⟨ix, hl, hne⟩ := lookup_any H d hd key
    have hh : hashKey P key d = (.ok (hf key), d) := by
      simp [hashKey, H.hash_ok, H.hash_quiet]
    have : pyDictContains P key d =
        (.ok (ix != DKIX_EMPTY && (assocGet eqv (dictAssoc d) key).isSome), d) := by
      simp only [pyDictContains, M.bind_ok hh, dictContainsKnownHash, M.bind_ok hl]; rfl
    simp only [dictContainsImpl315, this]
    cases hs : (assocGet eqv (dictAssoc d) key).isSome
    · simp
    · have := hne hs; simp [this]

/-- `dict.clear()`, `PyDict_Clear` and `_PyDict_Clear_LockHeld`, for every well-formed dict, combined
or split (embedded values or not): the result is `None` and the dict stays well formed with an empty
list; `PyDict_Clear` and `_PyDict_Clear_LockHeld` on something `PyDict_Check` refuses (a frozendict
included) change nothing. Source: `dict.clear` docstring ("Remove all items from the dict");
`Doc/c-api/dict.rst` `PyDict_Clear` ("Empty an existing dictionary of all key-value pairs"). -/
def ClearWrappersSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (hf : K → Int) (eqv : K → K → Bool) (isStr : K → Bool)
    (d : PyDict K V), (DictInv hf eqv isStr d ∨ SplitInv hf eqv isStr d) →
    ∃ d', dictClearImpl315 d = (.ok (), d') ∧ pyDictClear315 true d = d' ∧
      pyDictClearLockHeld315 true d = d' ∧
      (DictInv hf eqv isStr d' ∨ SplitInv hf eqv isStr d') ∧ dictAssoc d' = [] ∧
      pyDictClear315 false d = d ∧ pyDictClearLockHeld315 false d = d

theorem clearWrappersSpec_proven : ClearWrappersSpec := by
  intro K V _ hf eqv isStr d hd
  have h : (DictInv hf eqv isStr (dictClear d) ∨ SplitInv hf eqv isStr (dictClear d)) ∧
      dictAssoc (dictClear d) = [] := by
    rcases hd with hd | ⟨k, v, hb, w⟩
    · obtain ⟨h1, h2⟩ := clear_spec d hf eqv isStr hd
      exact ⟨Or.inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := dictClear_split d k v hb w
      exact ⟨h1.symm, h2⟩
  exact ⟨dictClear d, rfl, rfl, rfl, h.1, h.2, rfl, rfl⟩

/-- What one of the six list functions `F` (with its allocation `A` and what it keeps of each entry,
`pick`) does on `d`, as `ListsSpec` states it of each: something that is not a dict or frozendict is
`SystemError` with nothing done; one turn of the loop runs the allocation for `ma_used` entries, a
failure being the result in the state it left, starts over (one turn of fuel less) when `ma_used`
moved, and otherwise fills the list by a walk of the dict as the allocation left it; and as long as
the allocation keeps the dict well formed and never fails with the model's crash, `F` never fills a
list of the wrong length and a list it returns is the dict's list in order. -/
def ListFn {α : Type} [DecidableEq K] (hf : K → Int) (eqv : K → K → Bool) (isStr : K → Bool)
    (F : Bool → Nat → DM K V (List α)) (A : Nat → DM K V Unit) (pick : K × V → α)
    (d : PyDict K V) : Prop :=
  (∀ fuel, F false fuel d = (.error badInternalCall, d)) ∧
  (∀ fuel e s, A d.used d = (.error e, s) → F true (fuel + 1) d = (.error e, s)) ∧
  (∀ fuel s, A d.used d = (.ok (), s) → d.used ≠ s.used → F true (fuel + 1) d = F true fuel s) ∧
  (∀ fuel s, A d.used d = (.ok (), s) → d.used = s.used →
    (DictInv hf eqv isStr s ∨ SplitInv hf eqv isStr s) →
    F true (fuel + 1) d = (.ok ((dictAssoc s).map pick), s)) ∧
  ((∀ n s r s', (DictInv hf eqv isStr s ∨ SplitInv hf eqv isStr s) → A n s = (r, s') →
      (DictInv hf eqv isStr s' ∨ SplitInv hf eqv isStr s')) →
    (∀ n s e s', A n s = (.error e, s') → e ≠ crash "dict list fill") →
    (DictInv hf eqv isStr d ∨ SplitInv hf eqv isStr d) → ∀ fuel,
      (∀ e s, F true fuel d = (.error e, s) → e ≠ crash "dict list fill") ∧
      (∀ l s, F true fuel d = (.ok l, s) → l = (dictAssoc s).map pick))

/-- `PyDict_Keys`, `PyDict_Values`, `PyDict_Items` and their `_lock_held` bodies, each for every
allocation (`PyList_New`, and for items each `PyTuple_New(2)`), which may fail with an exception such
as `MemoryError` and may run finalizers that change the dict: each satisfies `ListFn` with its own
allocation, so each refuses a non-dict, each returns an allocation failure, each starts over when
`ma_used` moved, and each returns the dict's keys, values or pairs in order. For items, one turn
allocates the list, its failure the result, then the `n` tuples one by one, the first failure the
result. With allocations that run nothing, each gives the list of the dict it was given, unchanged.
Source: `Doc/c-api/dict.rst` (`PyDict_Items`: "Return a PyListObject containing all the items from
the dictionary"; `PyDict_Keys`, `PyDict_Values` likewise), the comment at :3830-3833; checked on
3.15.2 through `_testlimitedcapi.dict_keys`/`dict_values`/`dict_items` (a list, an int and a str
raise `SystemError: bad argument to internal function`). -/
def ListsSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (hf : K → Int) (eqv : K → K → Bool) (isStr : K → Bool)
    (alloc listNew : Nat → DM K V Unit) (tupleNew : DM K V Unit) (d : PyDict K V),
    ListFn hf eqv isStr (fun b f => keysLockHeld315 b alloc f) alloc Prod.fst d ∧
    ListFn hf eqv isStr (fun b f => pyDictKeys315 b alloc f) alloc Prod.fst d ∧
    ListFn hf eqv isStr (fun b f => valuesLockHeld315 b alloc f) alloc Prod.snd d ∧
    ListFn hf eqv isStr (fun b f => pyDictValues315 b alloc f) alloc Prod.snd d ∧
    ListFn hf eqv isStr (fun b f => itemsLockHeld315 b listNew tupleNew f)
      (itemsAlloc listNew tupleNew) id d ∧
    ListFn hf eqv isStr (fun b f => pyDictItems315 b listNew tupleNew f)
      (itemsAlloc listNew tupleNew) id d ∧
    (∀ n e s, listNew n d = (.error e, s) → itemsAlloc listNew tupleNew n d = (.error e, s)) ∧
    (∀ n s, listNew n d = (.ok (), s) → itemsAlloc listNew tupleNew n d = tuplesNew tupleNew n s) ∧
    tuplesNew tupleNew 0 d = (.ok (), d) ∧
    (∀ n e s, tupleNew d = (.error e, s) → tuplesNew tupleNew (n + 1) d = (.error e, s)) ∧
    (∀ n s, tupleNew d = (.ok (), s) → tuplesNew tupleNew (n + 1) d = tuplesNew tupleNew n s) ∧
    ((DictInv hf eqv isStr d ∨ SplitInv hf eqv isStr d) → ∀ fuel,
      keysLockHeld315 true quietAlloc (fuel + 1) d = (.ok ((dictAssoc d).map Prod.fst), d) ∧
      pyDictKeys315 true quietAlloc (fuel + 1) d = (.ok ((dictAssoc d).map Prod.fst), d) ∧
      valuesLockHeld315 true quietAlloc (fuel + 1) d = (.ok ((dictAssoc d).map Prod.snd), d) ∧
      pyDictValues315 true quietAlloc (fuel + 1) d = (.ok ((dictAssoc d).map Prod.snd), d) ∧
      itemsLockHeld315 true quietAlloc quietTuple (fuel + 1) d = (.ok (dictAssoc d), d) ∧
      pyDictItems315 true quietAlloc quietTuple (fuel + 1) d = (.ok (dictAssoc d), d))

theorem listAgain_fill [DecidableEq K] {hf : K → Int} {eqv : K → K → Bool} {isStr : K → Bool}
    {α : Type} (alloc : Nat → DM K V Unit) (pick : K × V → α) (fuel : Nat) (d s : PyDict K V)
    (ha : alloc d.used d = (.ok (), s)) (hu : d.used = s.used)
    (hs : DictInv hf eqv isStr s ∨ SplitInv hf eqv isStr s) :
    listAgain alloc pick (fuel + 1) d = (.ok ((dictAssoc s).map pick), s) := by
  have hlen := (wellFormed_ends s hs (s.body.nentries + s.used + 1) (by omega)).2.2
  have hmap : (dictItems s).map (fun e => pick (e.1, e.2.1)) = (dictAssoc s).map pick := by
    rw [← items_assoc s hs, List.map_map]; rfl
  have hlen' : ((dictAssoc s).map pick).length = s.used := by
    rw [← hmap, List.length_map, hlen]
  simp only [listAgain, ha]
  simp only [hu, bne_self_eq_false, Bool.false_eq_true, ite_false, hmap, hlen', ite_true]

theorem listAgain_wf [DecidableEq K] {hf : K → Int} {eqv : K → K → Bool} {isStr : K → Bool}
    {α : Type} (alloc : Nat → DM K V Unit) (pick : K × V → α)
    (hkeep : ∀ n s r s', (DictInv hf eqv isStr s ∨ SplitInv hf eqv isStr s) → alloc n s = (r, s') →
        (DictInv hf eqv isStr s' ∨ SplitInv hf eqv isStr s'))
    (hnc : ∀ n s e s', alloc n s = (.error e, s') → e ≠ crash "dict list fill") :
    ∀ (fuel : Nat) (d : PyDict K V), (DictInv hf eqv isStr d ∨ SplitInv hf eqv isStr d) →
      (∀ e s, listAgain alloc pick fuel d = (.error e, s) → e ≠ crash "dict list fill") ∧
      (∀ l s, listAgain alloc pick fuel d = (.ok l, s) → l = (dictAssoc s).map pick) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _
    refine ⟨fun e s h => ?_, fun l s h => ?_⟩
    · simp only [listAgain, M.unreachable, M.throw, Prod.mk.injEq, Except.error.injEq] at h
      rw [← h.1]; simp [crash]
    · simp [listAgain, M.unreachable, M.throw] at h
  | succ n ih =>
    intro d hd
    cases ha : alloc d.used d with
    | mk r s =>
      cases r with
      | error e0 =>
        have hr : listAgain alloc pick (n + 1) d = (.error e0, s) := by simp [listAgain, ha]
        rw [hr]
        refine ⟨fun e s' h => ?_, fun l s' h => ?_⟩
        · simp only [Prod.mk.injEq, Except.error.injEq] at h
          rw [← h.1]; exact hnc _ _ _ _ ha
        · simp at h
      | ok u =>
        have hs := hkeep d.used d (.ok u) s hd ha
        have ha' : alloc d.used d = (.ok (), s) := by cases u; exact ha
        by_cases hu : d.used = s.used
        · rw [listAgain_fill alloc pick n d s ha' hu hs]
          refine ⟨fun e s' h => by simp at h, fun l s' h => ?_⟩
          simp only [Prod.mk.injEq, Except.ok.injEq] at h
          rw [← h.1, h.2]
        · have hne : (d.used != s.used) = true := by simpa using hu
          have hr : listAgain alloc pick (n + 1) d = listAgain alloc pick n s := by
            simp [listAgain, ha', hne]
          rw [hr]
          exact ih s hs

theorem listLockHeld_listFn [DecidableEq K] {hf : K → Int} {eqv : K → K → Bool}
    {isStr : K → Bool} {α : Type} (A : Nat → DM K V Unit) (pick : K × V → α) (d : PyDict K V) :
    ListFn hf eqv isStr (fun b f => listLockHeld b A pick f) A pick d := by
  refine ⟨fun fuel => rfl, fun fuel e s h => ?_, fun fuel s h hne => ?_, fun fuel s h hu hs => ?_,
    fun hkeep hnc hd fuel => listAgain_wf A pick hkeep hnc fuel d hd⟩
  · simp [listLockHeld, listAgain, h]
  · have : (d.used != s.used) = true := by simpa using hne
    simp [listLockHeld, listAgain, h, this]
  · simp only [listLockHeld, Bool.not_true, Bool.false_eq_true, if_false]
    exact listAgain_fill A pick fuel d s h hu hs

theorem tuplesNew_quiet (n : Nat) (s : PyDict K V) :
    tuplesNew (quietTuple : DM K V Unit) n s = (.ok (), s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tuplesNew, quietTuple]; exact ih

theorem listsSpec_proven : ListsSpec := by
  intro K V _ hf eqv isStr alloc listNew tupleNew d
  refine ⟨listLockHeld_listFn alloc Prod.fst d, listLockHeld_listFn alloc Prod.fst d,
    listLockHeld_listFn alloc Prod.snd d, listLockHeld_listFn alloc Prod.snd d,
    listLockHeld_listFn _ id d, listLockHeld_listFn _ id d,
    fun n e s h => by simp [itemsAlloc, h], fun n s h => by simp [itemsAlloc, h], rfl,
    fun n e s h => by simp [tuplesNew, h], fun n s h => by simp [tuplesNew, h], fun hd fuel => ?_⟩
  have h0 : quietAlloc d.used d = (.ok (), d) := rfl
  have hi : itemsAlloc quietAlloc (quietTuple : DM K V Unit) d.used d = (.ok (), d) := by
    simp only [itemsAlloc, quietAlloc]; exact tuplesNew_quiet _ _
  have hk := listAgain_fill quietAlloc Prod.fst fuel d d h0 rfl hd
  have hv := listAgain_fill quietAlloc Prod.snd fuel d d h0 rfl hd
  have hit := listAgain_fill _ (id : K × V → K × V) fuel d d hi rfl hd
  simp only [List.map_id] at hit
  exact ⟨hk, hk, hv, hv, hit, hit⟩

end PyLean.DictSet

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

/-- `_PyDict_Next` (:3144-3205): `PyAnyDict_Check(op)` first (:3153-3154), `0` for anything else
(`NULL` excluded by the caller); the rest is `dictNext` (`Table.lean`), which gives the new `*ppos`,
the key, the value and the hash. -/
def pyDictNextInternal315 (isAny : Bool) (mp : PyDict K V) (pos : Int) : Option (Int × K × V × Int) :=
  if !isAny then none else dictNext mp pos

/-- `PyDict_Next` (:3226-3230): `_PyDict_Next` with `phash` NULL. -/
def pyDictNext315 (isAny : Bool) (mp : PyDict K V) (pos : Int) : Option (Int × K × V) :=
  match pyDictNextInternal315 isAny mp pos with
  | some (p, k, v, _) => some (p, k, v)
  | none => none

/-- The loop the comment at :3208-3224 prescribes: `i = 0; while (PyDict_Next(d, &i, &k, &v))`. -/
def nextWalk (isAny : Bool) (mp : PyDict K V) : Nat → Int → List (K × V)
  | 0, _ => []
  | fuel + 1, pos =>
    match pyDictNext315 isAny mp pos with
    | some (p, k, v) => (k, v) :: nextWalk isAny mp fuel p
    | none => []

theorem scanFrom_ge (l : List (Option (Ent K V))) (i j : Nat) (e : Ent K V) :
    scanFrom l i = some (j, e) → i ≤ j := by
  induction l generalizing i with
  | nil => simp [scanFrom]
  | cons x t ih =>
    cases x with
    | none => intro h; have := ih (i + 1) h; omega
    | some e' => intro h; simp [scanFrom] at h; omega

theorem nextWalk_eq (mp : PyDict K V) :
    ∀ fuel pos, nextWalk true mp fuel pos = (dictNextAll mp fuel pos).map (fun e => (e.1, e.2.1)) := by
  intro fuel
  induction fuel with
  | zero => intro pos; rfl
  | succ n ih =>
    intro pos
    simp only [nextWalk, pyDictNext315, pyDictNextInternal315, Bool.not_true, Bool.false_eq_true,
      if_false, dictNextAll]
    cases dictNext mp pos with
    | none => rfl
    | some r => obtain ⟨p, k, v, h⟩ := r; simp [ih]

/-- The same loop with `_PyDict_Next` and a `phash` (`set_update_dict_lock_held` in
`Objects/setobject.c` and `dict_dict_merge` walk this way): each step gives key, value and `*phash`. -/
def nextWalkH (isAny : Bool) (mp : PyDict K V) : Nat → Int → List (K × V × Int)
  | 0, _ => []
  | fuel + 1, pos =>
    match pyDictNextInternal315 isAny mp pos with
    | some (p, k, v, h) => (k, v, h) :: nextWalkH isAny mp fuel p
    | none => []

theorem scanFrom_get (l : List (Option (Ent K V))) (i j : Nat) (e : Ent K V) :
    scanFrom l i = some (j, e) → i ≤ j ∧ l[j - i]? = some (some e) := by
  induction l generalizing i with
  | nil => simp [scanFrom]
  | cons x t ih =>
    cases x with
    | none =>
      intro h
      obtain ⟨h1, h2⟩ := ih (i + 1) h
      refine ⟨by omega, ?_⟩
      have : j - i = (j - (i + 1)) + 1 := by omega
      rw [this]; simpa using h2
    | some e' =>
      intro h
      simp only [scanFrom, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp

theorem nextWalkH_eq (mp : PyDict K V) :
    ∀ fuel pos, nextWalkH true mp fuel pos = dictNextAll mp fuel pos := by
  intro fuel
  induction fuel with
  | zero => intro pos; rfl
  | succ n ih =>
    intro pos
    simp only [nextWalkH, pyDictNextInternal315, Bool.not_true, Bool.false_eq_true, if_false,
      dictNextAll]
    cases dictNext mp pos with
    | none => rfl
    | some r => obtain ⟨p, k, v, h⟩ := r; simp [ih]

/-- Every entry a walk of a well-formed dict reports carries the hash of its key. -/
theorem dictItems_hash [DecidableEq K] {hf : K → Int} {eqv : K → K → Bool} {isStr : K → Bool}
    (d : PyDict K V) (hd : DictInv hf eqv isStr d ∨ SplitInv hf eqv isStr d) :
    ∀ x ∈ dictItems d, x.2.2 = hf x.1 := by
  intro x hx
  rcases hd with hd | ⟨k, v, hb, w⟩
  · obtain ⟨k, hb, wk, _⟩ := hd.wf
    rw [dictItems_spec d k hb] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ix, hix⟩ := (mem_live k e).mp he
    exact wk.hashes ix e hix
  · rw [dictItems_split d k v hb w] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ix, e0, x, _, h1, _, rfl⟩ := mem_live_slot he
    exact w.core.hashes ix e0 h1

/-- `PyDict_Next` and `_PyDict_Next`, for every dict and position: on something that is not a dict
or frozendict they answer 0 at once; a negative position answers 0; a call that answers moves the
position forward, so the documented loop ends; and on a well-formed dict, combined or split, the
documented loop from 0 visits the dict's pairs in order, `ma_used` of them, then answers 0. The
`*phash` of `_PyDict_Next` is, on a well-formed dict, the hash of the key it reports, at every
position, and its loop from 0 gives each pair with the hash of its key. Source: `Doc/c-api/dict.rst`
`PyDict_Next` ("Iterate over all key-value pairs in the dictionary p ... Return true for each pair,
false when all pairs have been reported"), the comment at :3207-3224; `_PyDict_Next`'s `phash`
is the hash stored with the entry, which `set(d)` uses (checked on 3.15.2: a key whose `__hash__`
changed after insertion is found in `set(d)` only under its old hash). -/
def NextSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (hf : K → Int) (eqv : K → K → Bool) (isStr : K → Bool)
    (mp : PyDict K V),
    (∀ pos, pyDictNext315 false mp pos = none ∧ pyDictNextInternal315 false mp pos = none) ∧
    (∀ pos, pos < 0 → pyDictNext315 true mp pos = none) ∧
    (∀ pos p k v h, pyDictNextInternal315 true mp pos = some (p, k, v, h) → pos < p) ∧
    ((DictInv hf eqv isStr mp ∨ SplitInv hf eqv isStr mp) → ∀ fuel, mp.body.nentries + mp.used < fuel →
      nextWalk true mp fuel 0 = dictAssoc mp ∧ (nextWalk true mp fuel 0).length = mp.used ∧
      nextWalkH true mp fuel 0 = (dictAssoc mp).map (fun q => (q.1, q.2, hf q.1))) ∧
    ((DictInv hf eqv isStr mp ∨ SplitInv hf eqv isStr mp) →
      ∀ pos p k v h, pyDictNextInternal315 true mp pos = some (p, k, v, h) → h = hf k)

theorem nextSpec_proven : NextSpec := by
  intro K V _ hf eqv isStr mp
  refine ⟨fun pos => ⟨rfl, rfl⟩, fun pos hp => ?_, fun pos p k v h hs => ?_, fun hd fuel hf' => ?_,
    fun hd pos p k v h hs => ?_⟩
  · simp only [pyDictNext315, pyDictNextInternal315, Bool.not_true, Bool.false_eq_true, if_false,
      dictNext]
    cases mp.body with
    | split k v => simp [hp]
    | combined k => simp [hp]
  · simp only [pyDictNextInternal315, Bool.not_true, Bool.false_eq_true, if_false, dictNext] at hs
    cases hb : mp.body with
    | split k' v' =>
      rw [hb] at hs
      by_cases h1 : pos < 0 ∨ pos ≥ mp.used
      · simp [h1] at hs
      · simp only [h1, if_false] at hs
        split at hs
        · simp only [Option.some.injEq, Prod.mk.injEq] at hs; omega
        · simp at hs
    | combined k' =>
      rw [hb] at hs
      by_cases h1 : pos < 0 ∨ pos ≥ k'.nentries
      · simp [h1] at hs
      · simp only [h1, if_false] at hs
        split at hs
        · rename_i j e hsc
          have := scanFrom_ge _ _ _ _ hsc
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          omega
        · simp at hs
  · obtain ⟨_, hall, hlen⟩ := wellFormed_ends mp hd fuel hf'
    have hh := dictItems_hash mp hd
    refine ⟨?_, ?_, ?_⟩
    · rw [nextWalk_eq, hall, items_assoc mp hd]
    · rw [nextWalk_eq, hall, items_assoc mp hd, ← items_assoc mp hd, List.length_map, hlen]
    · rw [nextWalkH_eq, hall, ← items_assoc mp hd, List.map_map]
      conv => lhs; rw [← List.map_id (dictItems mp)]
      apply List.map_congr_left
      intro x hx
      obtain ⟨a, b, c⟩ := x
      have := hh _ hx
      simp only at this
      simp [this]
  · simp only [pyDictNextInternal315, Bool.not_true, Bool.false_eq_true, if_false, dictNext] at hs
    rcases hd with hd | ⟨kk, vv, hb, w⟩
    · obtain ⟨kk, hb, wk, _⟩ := hd.wf
      rw [hb] at hs
      by_cases h1 : pos < 0 ∨ pos ≥ kk.nentries
      · simp [h1] at hs
      · simp only [h1, if_false] at hs
        split at hs
        · rename_i j e hsc
          obtain ⟨hle, hget⟩ := scanFrom_get _ _ _ _ hsc
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨_, rfl, _, rfl⟩ := hs
          have : kk.entries[j]? = some (some e) := by
            rw [List.getElem?_drop] at hget
            have : pos.toNat + (j - pos.toNat) = j := by omega
            rwa [this] at hget
          exact wk.hashes j e ((entry_iff kk j e).mpr this)
        · simp at hs
    · rw [hb] at hs
      by_cases h1 : pos < 0 ∨ pos ≥ mp.used
      · simp [h1] at hs
      · simp only [h1, if_false] at hs
        split at hs
        · rename_i value e _ he
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨_, rfl, _, rfl⟩ := hs
          exact w.core.hashes _ e he
        · simp at hs

end PyLean.DictSet
