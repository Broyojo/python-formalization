import PyLean.Bytecode.SpecLoadAttr

/-!
The attribute specializations that read an instance's inline values or its managed dict, and the
type and keys versions that guard them, `Python/bytecodes.c` (CPython 3.15.2).

The machine's state for them (`State.lean`): a class has `tp_version_tag` (`ClassObj.version`),
`Py_TPFLAGS_INLINE_VALUES` (`inlineValues`) and the keys of `ht_cached_keys` in entry order
(`sharedKeys`) with their `dk_version` (`keysVersion`); an instance has its inline values indexed by
those keys (`InstObj.values`, `.null` an empty slot), their `valid` flag, their insertion order, and
its managed dict (`InstObj.dict`, `.null` before one is made). A type version is observable only
through the guards: a guard passes exactly when the type's current version is the cached one.
`typeModified` (`Protocol.lean`) gives a modified class and each of its subclasses a version that
no class had before (or none, `0`, once `MAX_VERSIONS_PER_CLASS` are used), and a key added to the
shared keys a new keys version, so a cached version names one state of the class.

Each statement is in the pattern of `SpecLoadAttr.lean`: on a state every guard accepts, the form
does its own body (which slot or entry it reads or writes, what it pushes); on a state some guard
rejects, it is the generic `LOAD_ATTR`/`STORE_ATTR`/`TO_BOOL` on the same state, which is how
`withDeopt` reads `DEOPT_IF`/`EXIT_IF`. A body that always exits fails the first kind of clause, a
guard dropped or reading the wrong field the second.

`UNLOCK_OBJECT` and `LOCK_OBJECT` are no-ops on the GIL build (`Python/ceval_macros.h:321-322`), the
build the project formalizes; `Py_XDECREF` of an old value is finalization scope.
-/

namespace PyLean.Bytecode

open Uop

/-! ## `TO_BOOL_ALWAYS_TRUE` -/

/-- `_REPLACE_WITH_TRUE` (`:591-595`) and `TO_BOOL_ALWAYS_TRUE` (`:597-602`: `unused/1 +
_RECORD_TOS_TYPE + _GUARD_TYPE_VERSION + _REPLACE_WITH_TRUE + POP_TOP`), cache `[type_version]`, for
every object model and value: `_REPLACE_WITH_TRUE` leaves `True` with the value above it
(`(value -- res, v)`); under the cached type version the macro replaces the value by `True` without
calling anything, and on another version it is the generic `TO_BOOL` on the same state. That the
cached version is that of a type with no `__bool__` or `__len__` is the specializer's check
(`_PyType_Validate(check_type_always_true)`, `Python/specialize.c:2899-2916`, `check_type_always_true` `:2853-2869`); any later assignment to
the class or a base gives it a new version (`typeModified`). -/
def ToBoolAlwaysTrueRules : Prop := ∀ (e : Env) (regs : Regs) (v : Val) (rest : List Val),
  _REPLACE_WITH_TRUE ⟨regs, v :: rest⟩ = .ok () ⟨regs, v :: .bool true :: rest⟩ ∧
  ∀ ver, typeVersionOf v regs = .ok ver regs →
    (ver ≠ cacheNat e 0 →
      execOp e .TO_BOOL_ALWAYS_TRUE ⟨regs, v :: rest⟩ = execOp e .TO_BOOL ⟨regs, v :: rest⟩) ∧
    (ver = cacheNat e 0 →
      execOp e .TO_BOOL_ALWAYS_TRUE ⟨regs, v :: rest⟩ = .ok () ⟨regs, .bool true :: rest⟩)

theorem toBoolAlwaysTrueRules_proven : ToBoolAlwaysTrueRules := by
  intro e regs v rest
  refine ⟨?_, fun ver hv => ⟨fun h => ?_, fun h => ?_⟩⟩
  · bc_simp [_REPLACE_WITH_TRUE]
  · bc_simp [execOp, withDeopt, TO_BOOL_ALWAYS_TRUE, _GUARD_TYPE_VERSION, hv, h]
  · bc_simp [execOp, withDeopt, TO_BOOL_ALWAYS_TRUE, _GUARD_TYPE_VERSION, _REPLACE_WITH_TRUE, POP_TOP, hv, h]

/-! ## `LOAD_ATTR_INSTANCE_VALUE` -/

/-- `LOAD_ATTR_INSTANCE_VALUE` (`:2908-2916`: `_GUARD_TYPE_VERSION + _CHECK_MANAGED_OBJECT_HAS_VALUES +
_LOAD_ATTR_INSTANCE_VALUE + POP_TOP + _PUSH_NULL_CONDITIONAL`), cache `[type_version, index]`, for
every object model: on another type version it is the generic `LOAD_ATTR`. Under the cached version,
for an instance: with invalid inline values (`_CHECK_MANAGED_OBJECT_HAS_VALUES`, `:2883-2888`) it is
`LOAD_ATTR`; with valid values, an empty slot at the cached index (`DEOPT_IF(attr_o == NULL)`,
`:2894`) is `LOAD_ATTR`, and a filled one replaces the owner by that very value (with a `NULL` above
it for the method form). A materialized dict does not matter while the values are valid: the uops
read only the values. -/
def LoadAttrInstanceValueRules : Prop := ∀ (e : Env) (regs : Regs) (o : Val) (rest : List Val) (ver : Nat),
  typeVersionOf o regs = .ok ver regs →
  (ver ≠ cacheNat e 0 →
    execOp e .LOAD_ATTR_INSTANCE_VALUE ⟨regs, o :: rest⟩ = execOp e .LOAD_ATTR ⟨regs, o :: rest⟩) ∧
  (ver = cacheNat e 0 → ∀ a i, o = .ref a → regs.rt.heap[a]? = some (.inst i) →
    (i.valid = false →
      execOp e .LOAD_ATTR_INSTANCE_VALUE ⟨regs, o :: rest⟩ = execOp e .LOAD_ATTR ⟨regs, o :: rest⟩) ∧
    (i.valid = true → valueAt i.values (cacheNat e 1) = .null →
      execOp e .LOAD_ATTR_INSTANCE_VALUE ⟨regs, o :: rest⟩ = execOp e .LOAD_ATTR ⟨regs, o :: rest⟩) ∧
    (i.valid = true → valueAt i.values (cacheNat e 1) ≠ .null →
      execOp e .LOAD_ATTR_INSTANCE_VALUE ⟨regs, o :: rest⟩ =
        .ok () ⟨regs, List.replicate (e.oparg &&& 1) .null ++ valueAt i.values (cacheNat e 1) :: rest⟩))

theorem loadAttrInstanceValueRules_proven : LoadAttrInstanceValueRules := by
  intro e regs o rest ver hv
  refine ⟨fun h => ?_, fun h a i hoa hi => ⟨fun hval => ?_, fun hval hn => ?_, fun hval hn => ?_⟩⟩
  · bc_simp [execOp, withDeopt, LOAD_ATTR_INSTANCE_VALUE, _GUARD_TYPE_VERSION, hv, h]
  · subst hoa
    bc_simp [execOp, withDeopt, LOAD_ATTR_INSTANCE_VALUE, _GUARD_TYPE_VERSION,
      _CHECK_MANAGED_OBJECT_HAS_VALUES, instOf, hv, h, hi, hval]
  · subst hoa
    bc_simp [execOp, withDeopt, LOAD_ATTR_INSTANCE_VALUE, _GUARD_TYPE_VERSION,
      _CHECK_MANAGED_OBJECT_HAS_VALUES, _LOAD_ATTR_INSTANCE_VALUE, instOf, hv, h, hi, hval, hn]
  · subst hoa
    have hb : (valueAt i.values (cacheNat e 1) == .null) = false := by simpa using hn
    bc_simp [execOp, withDeopt, LOAD_ATTR_INSTANCE_VALUE, _GUARD_TYPE_VERSION,
      _CHECK_MANAGED_OBJECT_HAS_VALUES, _LOAD_ATTR_INSTANCE_VALUE, POP_TOP, instOf, hv, h, hi, hval, hb,
      pushNull_eval]

/-! ## `LOAD_ATTR_WITH_HINT` -/

/-- What `_LOAD_ATTR_WITH_HINT` and `_STORE_ATTR_WITH_HINT` accept of a managed dict `d`: the hint is
below `dk_nentries`, the keys are `DICT_KEYS_UNICODE`, the entry at the hint is live (it is the
live entry at position `p`), its key is the name `name` (pointer identity, `keyIsName`), and its
value is not `NULL`. -/
def HintHit (rt : Rt) (d : DictObj) (hint : Nat) (name : String) (p : Nat) (en : DictEntry) : Prop :=
  hint < d.slots.size ∧ d.unicode = true ∧ hintEntry d hint = some (p, en) ∧
    keyIsName rt en.key name = true ∧ en.value ≠ .null

/-- `LOAD_ATTR_WITH_HINT` (`:2990-2997`: `_GUARD_TYPE_VERSION + _LOAD_ATTR_WITH_HINT + POP_TOP +
_PUSH_NULL_CONDITIONAL`), cache `[type_version, hint]`, for every object model: on another type
version it is the generic `LOAD_ATTR`. Under the cached version, for an instance whose name operand
is `co_names[oparg >> 1]`: without a managed dict (`:2954`) it is `LOAD_ATTR`; with one, a hit
(`HintHit`) replaces the owner by the entry's value (with a `NULL` above it for the method form),
and anything else (hint past `dk_nentries`, non-unicode keys, a deleted entry, another key, a
`NULL` value, `:2961-2976`) is `LOAD_ATTR`. -/
def LoadAttrWithHintRules : Prop := ∀ (e : Env) (regs : Regs) (o : Val) (rest : List Val) (ver : Nat),
  typeVersionOf o regs = .ok ver regs →
  (ver ≠ cacheNat e 0 →
    execOp e .LOAD_ATTR_WITH_HINT ⟨regs, o :: rest⟩ = execOp e .LOAD_ATTR ⟨regs, o :: rest⟩) ∧
  (ver = cacheNat e 0 → ∀ a i name, o = .ref a → regs.rt.heap[a]? = some (.inst i) →
    getName e (e.oparg >>> 1) regs = .ok name regs →
    (i.dict = .null →
      execOp e .LOAD_ATTR_WITH_HINT ⟨regs, o :: rest⟩ = execOp e .LOAD_ATTR ⟨regs, o :: rest⟩) ∧
    (∀ da d, i.dict = .ref da → regs.rt.heap[da]? = some (.dict d) →
      (∀ p en, HintHit regs.rt d (cacheNat e 1) name p en →
        execOp e .LOAD_ATTR_WITH_HINT ⟨regs, o :: rest⟩ =
          .ok () ⟨regs, List.replicate (e.oparg &&& 1) .null ++ en.value :: rest⟩) ∧
      ((¬ ∃ p en, HintHit regs.rt d (cacheNat e 1) name p en) →
        execOp e .LOAD_ATTR_WITH_HINT ⟨regs, o :: rest⟩ = execOp e .LOAD_ATTR ⟨regs, o :: rest⟩)))

/-- `_LOAD_ATTR_WITH_HINT` under a managed dict: it exits unless `HintHit`, and on a hit pushes the
value with the owner above it. -/
theorem loadAttrWithHint_body (e : Env) (regs : Regs) (o : Val) (rest : List Val) (a : Addr) (i : InstObj)
    (name : String) (da : Addr) (d : DictObj) (hoa : o = .ref a) (hi : regs.rt.heap[a]? = some (.inst i))
    (hn : getName e (e.oparg >>> 1) regs = .ok name regs) (hd : i.dict = .ref da)
    (hdd : regs.rt.heap[da]? = some (.dict d)) :
    (∀ p en, HintHit regs.rt d (cacheNat e 1) name p en →
      _LOAD_ATTR_WITH_HINT e ⟨regs, o :: rest⟩ = .ok () ⟨regs, o :: en.value :: rest⟩) ∧
    ((¬ ∃ p en, HintHit regs.rt d (cacheNat e 1) name p en) →
      ∃ s', _LOAD_ATTR_WITH_HINT e ⟨regs, o :: rest⟩ = .error .deopt s') := by
  subst hoa
  have hg : getDict (.ref da) regs.rt = .ok d regs.rt := by
    simp [getDict, getObj, hdd, bind, EStateM.bind, pure, EStateM.pure]
  refine ⟨fun p en ⟨h1, h2, h3, h4, h5⟩ => ?_, fun hno => ?_⟩
  · have h1' : ¬ (cacheNat e 1 ≥ d.slots.size) := by omega
    have h5' : (en.value == .null) = false := by simpa using h5
    bc_simp [_LOAD_ATTR_WITH_HINT, instOf, hi, hd, hg, h1', hn, h2, h3, h4, h5', readRt]
  · by_cases h1 : cacheNat e 1 ≥ d.slots.size
    · bc_simp [_LOAD_ATTR_WITH_HINT, instOf, hi, hd, hg, h1]
    · cases h2 : d.unicode
      · bc_simp [_LOAD_ATTR_WITH_HINT, instOf, hi, hd, hg, h1, hn, h2]
      · cases h3 : hintEntry d (cacheNat e 1) with
        | none => bc_simp [_LOAD_ATTR_WITH_HINT, instOf, hi, hd, hg, h1, hn, h2, h3]
        | some pe =>
          obtain ⟨p, en⟩ := pe
          by_cases h4 : keyIsName regs.rt en.key name = true
          · have h5 : en.value = .null :=
              Classical.byContradiction fun h5 => hno ⟨p, en, by omega, h2, h3, h4, h5⟩
            bc_simp [_LOAD_ATTR_WITH_HINT, instOf, hi, hd, hg, h1, hn, h2, h3, h4, h5, readRt]
          · bc_simp [_LOAD_ATTR_WITH_HINT, instOf, hi, hd, hg, h1, hn, h2, h3, h4, readRt]

theorem loadAttrWithHintRules_proven : LoadAttrWithHintRules := by
  intro e regs o rest ver hv
  refine ⟨fun h => ?_, fun h a i name hoa hi hn => ⟨fun hd => ?_, fun da d hd hdd => ⟨fun p en hh => ?_, fun hno => ?_⟩⟩⟩
  · bc_simp [execOp, withDeopt, LOAD_ATTR_WITH_HINT, _GUARD_TYPE_VERSION, hv, h]
  · subst hoa
    bc_simp [execOp, withDeopt, LOAD_ATTR_WITH_HINT, _GUARD_TYPE_VERSION, _LOAD_ATTR_WITH_HINT, instOf,
      hv, h, hi, hd]
  · have hb := (loadAttrWithHint_body e regs o rest a i name da d hoa hi hn hd hdd).1 p en hh
    simp only [execOp]
    apply withDeopt_ok
    have hg : _GUARD_TYPE_VERSION e ⟨regs, o :: rest⟩ = .ok () ⟨regs, o :: rest⟩ := by
      bc_simp [_GUARD_TYPE_VERSION, hv, h]
    simp only [LOAD_ATTR_WITH_HINT, bind, EStateM.bind, hg, hb]
    bc_simp [POP_TOP, pushNull_eval]
  · obtain ⟨s', hb⟩ := (loadAttrWithHint_body e regs o rest a i name da d hoa hi hn hd hdd).2 hno
    simp only [execOp]
    refine withDeopt_of (s' := s') ?_
    have hg : _GUARD_TYPE_VERSION e ⟨regs, o :: rest⟩ = .ok () ⟨regs, o :: rest⟩ := by
      bc_simp [_GUARD_TYPE_VERSION, hv, h]
    simp only [LOAD_ATTR_WITH_HINT, bind, EStateM.bind, hg, hb]

/-! ## `STORE_ATTR_INSTANCE_VALUE` -/

/-- `STORE_ATTR_INSTANCE_VALUE` (`:3142-3149`: `_LOCK_OBJECT + _GUARD_TYPE_VERSION_LOCKED +
_GUARD_DORV_NO_DICT + _STORE_ATTR_INSTANCE_VALUE + POP_TOP`) on `(value, owner)`, cache
`[type_version, index]`, for every object model: on another type version
(`_GUARD_TYPE_VERSION_LOCKED`, `:2868-2876`) it is the generic `STORE_ATTR`. Under the cached
version, for an instance: with a managed dict or invalid inline values (`_GUARD_DORV_NO_DICT`,
`:3107-3117`) it is `STORE_ATTR`; otherwise the value goes into inline slot `index`, which joins the
insertion order if it was empty (`:3125-3132`), and both operands are popped. -/
def StoreAttrInstanceValueRules : Prop := ∀ (e : Env) (regs : Regs) (o v : Val) (rest : List Val) (ver : Nat),
  typeVersionOf o regs = .ok ver regs →
  (ver ≠ cacheNat e 0 →
    execOp e .STORE_ATTR_INSTANCE_VALUE ⟨regs, o :: v :: rest⟩ = execOp e .STORE_ATTR ⟨regs, o :: v :: rest⟩) ∧
  (ver = cacheNat e 0 → ∀ a i, o = .ref a → regs.rt.heap[a]? = some (.inst i) →
    (i.dict ≠ .null ∨ i.valid = false →
      execOp e .STORE_ATTR_INSTANCE_VALUE ⟨regs, o :: v :: rest⟩ = execOp e .STORE_ATTR ⟨regs, o :: v :: rest⟩) ∧
    (i.dict = .null → i.valid = true →
      execOp e .STORE_ATTR_INSTANCE_VALUE ⟨regs, o :: v :: rest⟩ =
        .ok () ⟨{ regs with rt := { regs.rt with heap := (regs.rt.heap.setIfInBounds a
          (.inst { i with values := setValueAt i.values (cacheNat e 1) v,
                          order := if valueAt i.values (cacheNat e 1) = .null
                            then i.order.push (cacheNat e 1) else i.order })) } }, rest⟩))

theorem storeAttrInstanceValueRules_proven : StoreAttrInstanceValueRules := by
  intro e regs o v rest ver hv
  refine ⟨fun h => ?_, fun h a i hoa hi => ⟨fun hd => ?_, fun hd hval => ?_⟩⟩
  · bc_simp [execOp, withDeopt, STORE_ATTR_INSTANCE_VALUE, _LOCK_OBJECT, _GUARD_TYPE_VERSION_LOCKED, hv, h]
  · subst hoa
    have hb : (i.dict != .null || !i.valid) = true := by
      rcases hd with hd | hd <;> simp [hd]
    bc_simp [execOp, withDeopt, STORE_ATTR_INSTANCE_VALUE, _LOCK_OBJECT, _GUARD_TYPE_VERSION_LOCKED,
      _GUARD_DORV_NO_DICT, instOf, hv, h, hi, hb]
  · subst hoa
    bc_simp [execOp, withDeopt, STORE_ATTR_INSTANCE_VALUE, _LOCK_OBJECT, _GUARD_TYPE_VERSION_LOCKED,
      _GUARD_DORV_NO_DICT, _STORE_ATTR_INSTANCE_VALUE, POP_TOP, instOf, storeValue, setObj, hv, h, hi, hd,
      hval]

/-! ## `STORE_ATTR_WITH_HINT` -/

/-- `STORE_ATTR_WITH_HINT` (`:3186-3191`: `_GUARD_TYPE_VERSION + _STORE_ATTR_WITH_HINT + POP_TOP`) on
`(value, owner)`, cache `[type_version, hint]`, for every object model: on another type version it is
the generic `STORE_ATTR`. Under the cached version, for an instance whose name operand is
`co_names[oparg]`: without a managed dict (`:3155`) it is `STORE_ATTR`; with one, a hit (`HintHit`,
`:3159-3173`) gives that entry the value, the rest of the dict (its keys and `dk_version`)
unchanged, and pops both operands; anything else is `STORE_ATTR`. -/
def StoreAttrWithHintRules : Prop := ∀ (e : Env) (regs : Regs) (o v : Val) (rest : List Val) (ver : Nat),
  typeVersionOf o regs = .ok ver regs →
  (ver ≠ cacheNat e 0 →
    execOp e .STORE_ATTR_WITH_HINT ⟨regs, o :: v :: rest⟩ = execOp e .STORE_ATTR ⟨regs, o :: v :: rest⟩) ∧
  (ver = cacheNat e 0 → ∀ a i name, o = .ref a → regs.rt.heap[a]? = some (.inst i) →
    getName e e.oparg regs = .ok name regs →
    (i.dict = .null →
      execOp e .STORE_ATTR_WITH_HINT ⟨regs, o :: v :: rest⟩ = execOp e .STORE_ATTR ⟨regs, o :: v :: rest⟩) ∧
    (∀ da d, i.dict = .ref da → regs.rt.heap[da]? = some (.dict d) →
      (∀ p en, HintHit regs.rt d (cacheNat e 1) name p en →
        execOp e .STORE_ATTR_WITH_HINT ⟨regs, o :: v :: rest⟩ =
          .ok () ⟨{ regs with rt := { regs.rt with heap := (regs.rt.heap.setIfInBounds da
            (.dict { d with entries := d.entries.set! p { en with value := v } })) } }, rest⟩) ∧
      ((¬ ∃ p en, HintHit regs.rt d (cacheNat e 1) name p en) →
        execOp e .STORE_ATTR_WITH_HINT ⟨regs, o :: v :: rest⟩ = execOp e .STORE_ATTR ⟨regs, o :: v :: rest⟩)))

theorem storeAttrWithHint_body (e : Env) (regs : Regs) (o v : Val) (rest : List Val) (a : Addr) (i : InstObj)
    (name : String) (da : Addr) (d : DictObj) (hoa : o = .ref a) (hi : regs.rt.heap[a]? = some (.inst i))
    (hn : getName e e.oparg regs = .ok name regs) (hd : i.dict = .ref da)
    (hdd : regs.rt.heap[da]? = some (.dict d)) :
    (∀ p en, HintHit regs.rt d (cacheNat e 1) name p en →
      _STORE_ATTR_WITH_HINT e ⟨regs, o :: v :: rest⟩ =
        .ok () ⟨{ regs with rt := { regs.rt with heap := (regs.rt.heap.setIfInBounds da
          (.dict { d with entries := d.entries.set! p { en with value := v } })) } }, o :: rest⟩) ∧
    ((¬ ∃ p en, HintHit regs.rt d (cacheNat e 1) name p en) →
      ∃ s', _STORE_ATTR_WITH_HINT e ⟨regs, o :: v :: rest⟩ = .error .deopt s') := by
  subst hoa
  have hg : getDict (.ref da) regs.rt = .ok d regs.rt := by
    simp [getDict, getObj, hdd, bind, EStateM.bind, pure, EStateM.pure]
  refine ⟨fun p en ⟨h1, h2, h3, h4, h5⟩ => ?_, fun hno => ?_⟩
  · have h1' : ¬ (cacheNat e 1 ≥ d.slots.size) := by omega
    have h5' : (en.value == .null) = false := by simpa using h5
    bc_simp [_STORE_ATTR_WITH_HINT, instOf, hi, hd, hg, h1', hn, h2, h3, h4, h5', readRt, putDict, setObj]
  · by_cases h1 : cacheNat e 1 ≥ d.slots.size
    · bc_simp [_STORE_ATTR_WITH_HINT, instOf, hi, hd, hg, h1, hn]
    · cases h2 : d.unicode
      · bc_simp [_STORE_ATTR_WITH_HINT, instOf, hi, hd, hg, h1, hn, h2]
      · cases h3 : hintEntry d (cacheNat e 1) with
        | none => bc_simp [_STORE_ATTR_WITH_HINT, instOf, hi, hd, hg, h1, hn, h2, h3]
        | some pe =>
          obtain ⟨p, en⟩ := pe
          by_cases h4 : keyIsName regs.rt en.key name = true
          · have h5 : en.value = .null :=
              Classical.byContradiction fun h5 => hno ⟨p, en, by omega, h2, h3, h4, h5⟩
            bc_simp [_STORE_ATTR_WITH_HINT, instOf, hi, hd, hg, h1, hn, h2, h3, h4, h5, readRt]
          · bc_simp [_STORE_ATTR_WITH_HINT, instOf, hi, hd, hg, h1, hn, h2, h3, h4, readRt]

theorem storeAttrWithHintRules_proven : StoreAttrWithHintRules := by
  intro e regs o v rest ver hv
  refine ⟨fun h => ?_, fun h a i name hoa hi hn => ⟨fun hd => ?_, fun da d hd hdd => ⟨fun p en hh => ?_, fun hno => ?_⟩⟩⟩
  · bc_simp [execOp, withDeopt, STORE_ATTR_WITH_HINT, _GUARD_TYPE_VERSION, hv, h]
  · subst hoa
    bc_simp [execOp, withDeopt, STORE_ATTR_WITH_HINT, _GUARD_TYPE_VERSION, _STORE_ATTR_WITH_HINT, instOf,
      hv, h, hi, hd]
  · have hb := (storeAttrWithHint_body e regs o v rest a i name da d hoa hi hn hd hdd).1 p en hh
    simp only [execOp]
    apply withDeopt_ok
    have hg : _GUARD_TYPE_VERSION e ⟨regs, o :: v :: rest⟩ = .ok () ⟨regs, o :: v :: rest⟩ := by
      bc_simp [_GUARD_TYPE_VERSION, hv, h]
    simp only [STORE_ATTR_WITH_HINT, bind, EStateM.bind, hg, hb]
    bc_simp [POP_TOP]
  · obtain ⟨s', hb⟩ := (storeAttrWithHint_body e regs o v rest a i name da d hoa hi hn hd hdd).2 hno
    simp only [execOp]
    refine withDeopt_of (s' := s') ?_
    have hg : _GUARD_TYPE_VERSION e ⟨regs, o :: v :: rest⟩ = .ok () ⟨regs, o :: v :: rest⟩ := by
      bc_simp [_GUARD_TYPE_VERSION, hv, h]
    simp only [STORE_ATTR_WITH_HINT, bind, EStateM.bind, hg, hb]

/-! ## `LOAD_ATTR_METHOD_WITH_VALUES`, `LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES` -/

/-- `LOAD_ATTR_METHOD_WITH_VALUES` (`:4253-4259`) and `LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES`
(`:4287-4293`): `_GUARD_TYPE_VERSION + _GUARD_DORV_VALUES_INST_ATTR_FROM_DICT + _GUARD_KEYS_VERSION`,
then the body; cache `[type_version, keys_version, descr]`; for every object model. On another type
version each is the generic `LOAD_ATTR`. Under the cached version, for an instance of a class `c`
defined in Python: with invalid inline values (`:4228-4233`) each is `LOAD_ATTR`; with valid ones,
if `c`'s shared keys have another `dk_version` (`:4235-4240`) each is `LOAD_ATTR`, and otherwise the
method form leaves the cached descriptor with the owner above it as `self` (`:4242-4251`) and the
other replaces the owner by it (`:4279-4285`). That the name is then not a shared key, so no
instance with valid values can shadow the class attribute, is the specializer's check
(`Python/specialize.c:1280-1291`) kept true by the keys version. -/
def MethodWithValuesRules : Prop := ∀ (e : Env) (regs : Regs) (o : Val) (rest : List Val) (ver : Nat),
  typeVersionOf o regs = .ok ver regs →
  (ver ≠ cacheNat e 0 →
    execOp e .LOAD_ATTR_METHOD_WITH_VALUES ⟨regs, o :: rest⟩ = execOp e .LOAD_ATTR ⟨regs, o :: rest⟩ ∧
    execOp e .LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES ⟨regs, o :: rest⟩ = execOp e .LOAD_ATTR ⟨regs, o :: rest⟩) ∧
  (ver = cacheNat e 0 → ∀ a i, o = .ref a → regs.rt.heap[a]? = some (.inst i) →
    (i.valid = false →
      execOp e .LOAD_ATTR_METHOD_WITH_VALUES ⟨regs, o :: rest⟩ = execOp e .LOAD_ATTR ⟨regs, o :: rest⟩ ∧
      execOp e .LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES ⟨regs, o :: rest⟩ = execOp e .LOAD_ATTR ⟨regs, o :: rest⟩) ∧
    (i.valid = true → ∀ ca c, i.cls = .ref ca → regs.rt.heap[ca]? = some (.cls c) →
      (c.keysVersion ≠ cacheNat e 1 →
        execOp e .LOAD_ATTR_METHOD_WITH_VALUES ⟨regs, o :: rest⟩ = execOp e .LOAD_ATTR ⟨regs, o :: rest⟩ ∧
        execOp e .LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES ⟨regs, o :: rest⟩ = execOp e .LOAD_ATTR ⟨regs, o :: rest⟩) ∧
      (c.keysVersion = cacheNat e 1 →
        execOp e .LOAD_ATTR_METHOD_WITH_VALUES ⟨regs, o :: rest⟩ =
          .ok () ⟨regs, o :: (e.cache[2]?).getD .null :: rest⟩ ∧
        execOp e .LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES ⟨regs, o :: rest⟩ =
          .ok () ⟨regs, (e.cache[2]?).getD .null :: rest⟩)))

theorem methodWithValuesRules_proven : MethodWithValuesRules := by
  intro e regs o rest ver hv
  refine ⟨fun h => ⟨?_, ?_⟩, fun h a i hoa hi => ⟨fun hval => ⟨?_, ?_⟩, fun hval ca c hc hca =>
    ⟨fun hk => ⟨?_, ?_⟩, fun hk => ⟨?_, ?_⟩⟩⟩⟩
  · bc_simp [execOp, withDeopt, LOAD_ATTR_METHOD_WITH_VALUES, _GUARD_TYPE_VERSION, hv, h]
  · bc_simp [execOp, withDeopt, LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES, _GUARD_TYPE_VERSION, hv, h]
  all_goals subst hoa
  · bc_simp [execOp, withDeopt, LOAD_ATTR_METHOD_WITH_VALUES, _GUARD_TYPE_VERSION,
      _GUARD_DORV_VALUES_INST_ATTR_FROM_DICT, instOf, hv, h, hi, hval]
  · bc_simp [execOp, withDeopt, LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES, _GUARD_TYPE_VERSION,
      _GUARD_DORV_VALUES_INST_ATTR_FROM_DICT, instOf, hv, h, hi, hval]
  · bc_simp [execOp, withDeopt, LOAD_ATTR_METHOD_WITH_VALUES, _GUARD_TYPE_VERSION,
      _GUARD_DORV_VALUES_INST_ATTR_FROM_DICT, _GUARD_KEYS_VERSION, instOf, typeOf, classRec, hv, h, hi, hval,
      hc, hca, hk]
  · bc_simp [execOp, withDeopt, LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES, _GUARD_TYPE_VERSION,
      _GUARD_DORV_VALUES_INST_ATTR_FROM_DICT, _GUARD_KEYS_VERSION, instOf, typeOf, classRec, hv, h, hi, hval,
      hc, hca, hk]
  · bc_simp [execOp, withDeopt, LOAD_ATTR_METHOD_WITH_VALUES, _GUARD_TYPE_VERSION,
      _GUARD_DORV_VALUES_INST_ATTR_FROM_DICT, _GUARD_KEYS_VERSION, _LOAD_ATTR_METHOD_WITH_VALUES, instOf,
      typeOf, classRec, hv, h, hi, hval, hc, hca, hk]
  · bc_simp [execOp, withDeopt, LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES, _GUARD_TYPE_VERSION,
      _GUARD_DORV_VALUES_INST_ATTR_FROM_DICT, _GUARD_KEYS_VERSION, _LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES,
      instOf, typeOf, classRec, hv, h, hi, hval, hc, hca, hk]

/-! ## Tier-2 guards: `_GUARD_TYPE`, `_GUARD_BUILTINS_IS_CANONICAL` -/

/-- `_GUARD_TYPE` (`:2878-2881`, tier 2) and `_GUARD_BUILTINS_IS_CANONICAL` (`:2338-2340`, tier 2), on
every state: `_GUARD_TYPE` passes, changing nothing, exactly when `Py_TYPE(owner)` is the type object
of its operand (cache position 0) and otherwise exits with the state as it was;
`_GUARD_BUILTINS_IS_CANONICAL` passes exactly when the frame's `f_builtins` is the interpreter's
builtins dict and otherwise exits. An exit restarts the instruction in tier 1. -/
def Tier2TypeGuardRules : Prop :=
  (∀ (e : Env) (regs : Regs) (o t : Val) (rest : List Val), typeOf o regs.rt = .ok t regs.rt →
    (t = (e.cache[0]?).getD .null → _GUARD_TYPE e ⟨regs, o :: rest⟩ = .ok () ⟨regs, o :: rest⟩) ∧
    (t ≠ (e.cache[0]?).getD .null → _GUARD_TYPE e ⟨regs, o :: rest⟩ = .error .deopt ⟨regs, o :: rest⟩)) ∧
  (∀ (regs : Regs) (stack : List Val),
    (regs.frame.builtins = regs.rt.builtinsDict →
      _GUARD_BUILTINS_IS_CANONICAL ⟨regs, stack⟩ = .ok () ⟨regs, stack⟩) ∧
    (regs.frame.builtins ≠ regs.rt.builtinsDict →
      _GUARD_BUILTINS_IS_CANONICAL ⟨regs, stack⟩ = .error .deopt ⟨regs, stack⟩))

theorem tier2TypeGuardRules_proven : Tier2TypeGuardRules := by
  refine ⟨fun e regs o t rest ht => ⟨fun h => ?_, fun h => ?_⟩, fun regs stack => ⟨fun h => ?_, fun h => ?_⟩⟩
  · bc_simp [_GUARD_TYPE, ht, h]
  · bc_simp [_GUARD_TYPE, ht, h]
  · bc_simp [_GUARD_BUILTINS_IS_CANONICAL, getFrame, readRt, h]
  · bc_simp [_GUARD_BUILTINS_IS_CANONICAL, getFrame, readRt, h]

def InlineValuesRules : Prop :=
  ToBoolAlwaysTrueRules ∧ LoadAttrInstanceValueRules ∧ LoadAttrWithHintRules ∧ StoreAttrInstanceValueRules ∧
    StoreAttrWithHintRules ∧ MethodWithValuesRules ∧ Tier2TypeGuardRules

theorem inlineValuesRules_proven : InlineValuesRules :=
  ⟨toBoolAlwaysTrueRules_proven, loadAttrInstanceValueRules_proven, loadAttrWithHintRules_proven,
    storeAttrInstanceValueRules_proven, storeAttrWithHintRules_proven, methodWithValuesRules_proven,
    tier2TypeGuardRules_proven⟩

end PyLean.Bytecode
