import PyLean.TypeObj.PropsSetClass

/-!
Attribute lookup on every branch (`Objects/typeobject.c`, CPython 3.15.2): `find_name_in_mro`,
`call_attribute`, `_Py_slot_tp_getattr_hook`, `_Py_type_getattro_stackref`, `do_super_lookup`,
`super_getattro`, `supercheck`.
-/

namespace PyLean.TypeObj

/-! ## `find_name_in_mro` -/

/-- **`find_name_in_mro` over the MRO, exactly.** `Objects/typeobject.c:6193-6243`: the value of
the first class of the MRO whose dict has the name, and nothing when no class has it; a type
without an MRO yet (one being readied, `:6202-6214`) finds nothing. Scope: the model's class
dicts have string keys and names are `str`, so the `DKIX_ERROR` and hash-failure paths
(`:6195-6198`, `:6227-6231`), which CPython also reports as "not found", do not arise. -/
def FindNameInMroExact : Prop :=
  ∀ (w : World) (t : Addr) (n : Name),
    ((tdata w t).mro = none → findInMro w t n = none) ∧
    (∀ mro, (tdata w t).mro = some mro →
      (∀ pre c post v, mro = pre ++ c :: post → (∀ x ∈ pre, NameDict.get? (tdata w x).dict n = none) →
        NameDict.get? (tdata w c).dict n = some v → findInMro w t n = some v) ∧
      ((∀ x ∈ mro, NameDict.get? (tdata w x).dict n = none) → findInMro w t n = none))

theorem findInMroList_none (w : World) (n : Name) :
    ∀ mro : List Addr, (∀ x ∈ mro, NameDict.get? (tdata w x).dict n = none) → findInMroList w mro n = none := by
  intro mro
  induction mro with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    simp only [findInMroList, h x List.mem_cons_self]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem findNameInMroExact_proven : FindNameInMroExact := by
  intro w t n
  refine ⟨fun h => by simp [findInMro, h, findInMroList], fun mro h => ⟨fun pre c post v hm hpre hc => ?_,
    fun hn => by simp only [findInMro, h, Option.getD_some]; exact findInMroList_none w n mro hn⟩⟩
  simp only [findInMro, h, Option.getD_some, hm]
  exact typeLookupFirstInMro_proven w pre c post n v
    (fun x hx => by simp [NameDict.contains, hpre x hx]) hc

/-! ## `call_attribute` -/

/-- **`call_attribute`, every branch.** `Objects/typeobject.c:11065-11088`: a method descriptor
(`Py_TPFLAGS_METHOD_DESCRIPTOR`) is called with `(self, name)`; another descriptor is bound with
`tp_descr_get(attr, self, type(self))` and the result called with `(name,)`, an exception from
binding propagating; anything else is called with `(name,)`. -/
def CallAttributeExact : Prop :=
  ∀ (rt : Rt) (self attr : Val) (n : Name) (w : World),
    ((tdata w (typeOf w attr)).methodDescriptor = true →
      callAttribute rt self attr n w = rt.call attr [self, .str n] [] w) ∧
    ((tdata w (typeOf w attr)).methodDescriptor = false →
      (slotOf w (typeOf w attr) .tp_descr_get = none → callAttribute rt self attr n w = rt.call attr [.str n] [] w) ∧
      (∀ f, slotOf w (typeOf w attr) .tp_descr_get = some f →
        (∀ b w1, callDescrGet rt f attr (some self) (some (.obj (typeOf w self))) w = .ok b w1 →
          callAttribute rt self attr n w = rt.call b [.str n] [] w1) ∧
        (∀ e w1, callDescrGet rt f attr (some self) (some (.obj (typeOf w self))) w = .err e w1 →
          callAttribute rt self attr n w = .err e w1)))

theorem callAttributeExact_proven : CallAttributeExact := by
  intro rt self attr n w
  refine ⟨fun h => by simp [callAttribute, h], fun h => ⟨fun hg => by simp [callAttribute, h, hg],
    fun f hg => ⟨fun b w1 hd => by simp [callAttribute, h, hg, hd], fun e w1 hd => by simp [callAttribute, h, hg, hd]⟩⟩⟩

/-! ## `_Py_slot_tp_getattr_hook` -/

/-- **`_Py_slot_tp_getattr_hook`, every branch.** `Objects/typeobject.c:11090-11139`:
* without `__getattr__` in the MRO, `__getattribute__` is called through `vectorcall_method`
  (`_Py_slot_tp_getattro`, `:11104-11110`);
* with `__getattr__` and the default `__getattribute__` (object's wrapper, the case of every
  class that does not override it): the generic lookup runs with `suppress`; its result is
  returned, its exception propagates, and a missing attribute calls `__getattr__` through
  `call_attribute` (`:11116-11126`);
* with an overriding `__getattribute__`: it is called through `call_attribute`; an
  `AttributeError` from it calls `__getattr__`, any other result or exception is final
  (`:11127-11134`). -/
def GetattrHookExact : Prop :=
  ∀ (rt : Rt) (self : Val) (n : Name) (w : World),
    (findInMro w (typeOf w self) "__getattr__" = none →
      slotTpGetattrHook rt self n w = vectorcallMethod rt "__getattribute__" [self, .str n] w) ∧
    (∀ ga, findInMro w (typeOf w self) "__getattr__" = some ga →
      (isGenericGetattribute w (findInMro w (typeOf w self) "__getattribute__") = true →
        (∀ r w1, genericGetAttrSup rt self n true w = .ok (some r) w1 → slotTpGetattrHook rt self n w = .ok r w1) ∧
        (∀ w1, genericGetAttrSup rt self n true w = .ok none w1 →
          slotTpGetattrHook rt self n w = callAttribute rt self ga n w1) ∧
        (∀ e w1, genericGetAttrSup rt self n true w = .err e w1 → slotTpGetattrHook rt self n w = .err e w1)) ∧
      (∀ gb, findInMro w (typeOf w self) "__getattribute__" = some gb →
        isGenericGetattribute w (some gb) = false →
        (∀ r w1, callAttribute rt self gb n w = .ok r w1 → slotTpGetattrHook rt self n w = .ok r w1) ∧
        (∀ e w1, callAttribute rt self gb n w = .err e w1 →
          (excMatches w1 e B.AttributeError = true → slotTpGetattrHook rt self n w = callAttribute rt self ga n w1) ∧
          (excMatches w1 e B.AttributeError = false → slotTpGetattrHook rt self n w = .err e w1))))

theorem getattrHookExact_proven : GetattrHookExact := by
  intro rt self n w
  refine ⟨fun h => by simp [slotTpGetattrHook, h, slotTpGetattro], fun ga h => ⟨fun hg => ?_, fun gb hb hg => ?_⟩⟩
  · refine ⟨fun r w1 hr => ?_, fun w1 hr => ?_, fun e w1 hr => ?_⟩ <;>
      simp only [slotTpGetattrHook, M.bind_app, getW_app, h, hg, ite_true, hr, M.pure_app]
  · refine ⟨fun r w1 hr => ?_, fun e w1 hr => ⟨fun hm => ?_, fun hm => ?_⟩⟩
    · simp only [slotTpGetattrHook, M.bind_app, getW_app, h, hb, hg, Bool.false_eq_true, ite_false,
        catchMatch, tryM_app, hr]
    · simp only [slotTpGetattrHook, M.bind_app, getW_app, h, hb, hg, Bool.false_eq_true, ite_false,
        catchMatch, tryM_app, hr, hm, ite_true]
    · simp only [slotTpGetattrHook, M.bind_app, getW_app, h, hb, hg, Bool.false_eq_true, ite_false,
        catchMatch, tryM_app, hr, hm, raise_app]

/-- Of the `slotdefs` entries that have a wrapper, `__getattribute__` is the one whose slot is
`tp_getattro`: `__getattr__` fills the same slot with `wrapper = NULL`
(`Objects/typeobject.c:11699-11703`). A fact of the table. -/
theorem slotdefs_getattro_wrapper :
    ∀ p ∈ slotdefs, p.wrapper.isSome = true → (p.name = "__getattribute__" ↔ p.slot = .tp_getattro) := by
  decide

/-- **The generic-`__getattribute__` test of `_Py_slot_tp_getattr_hook`, exactly.**
`Objects/typeobject.c:11116-11119`: `getattribute == NULL || (Py_IS_TYPE(getattribute,
&PyWrapperDescr_Type) && ((PyWrapperDescrObject *)getattribute)->d_wrapped ==
PyObject_GenericGetAttr)`. This is the branch condition of `GetattrHookExact`, which holds for any
definition of `isGenericGetattribute`; this property pins the condition itself.

The model names a C function by the slot it fills and its family (`SlotFn`, `Model.lean:105-109`),
so `d_wrapped == PyObject_GenericGetAttr` reads: the descriptor's slotdef fills `tp_getattro` and
its family is `object`'s. The statement says the test
* holds when `__getattribute__` is not found;
* fails for any object whose type is not exactly `wrapper_descriptor` (`Py_IS_TYPE`, no subclass);
* for a `wrapper_descriptor`, holds iff `d_base` fills `tp_getattro` and `d_wrapped` is object's.
Precondition (type invariant): `d_base` is a `slotdefs` entry with a wrapper, the only kind
`add_operators` (`typeobject.c:12570-12571`) and the builtin table make.

Wrong-function test (each fails the statement): `fun _ _ => true` and the definition before
2026-11-28, which tested `d_wrapped`'s family alone, both accept `object.__repr__` (slot
`tp_repr`, family `object`); a test of the name alone accepts `type.__getattribute__` (family
`type`); `fun _ _ => false` rejects `none`; a test that skips the exact type check accepts a
non-`wrapper_descriptor` value. CPython 3.15.2 agrees on each case: with `__getattr__` defined,
`__getattribute__ = object.__repr__` raises `TypeError: expected 0 arguments, got 1` and
`type.__getattribute__` raises the descriptor's `TypeError`, where the generic path would return
the attribute (`difftest/typeobj_diff.py`, `fam_getattr_hook`). -/
def GenericGetattributeExact : Prop :=
  ∀ (w : World),
    isGenericGetattribute w none = true ∧
    ∀ (ga : Val),
      (typeOf w ga ≠ B.wrapperDescr → isGenericGetattribute w (some ga) = false) ∧
      (∀ (owner : Addr) (p : SlotDef) (f : SlotFn),
        typeOf w ga = B.wrapperDescr →
        payloadOf w ga = some (.wrapperDescr owner p f) →
        p ∈ slotdefs → p.wrapper.isSome = true →
        (isGenericGetattribute w (some ga) = true ↔ p.slot = .tp_getattro ∧ f = .c .object))

theorem genericGetattributeExact_proven : GenericGetattributeExact := by
  intro w
  refine ⟨rfl, fun ga => ⟨fun ht => ?_, fun owner p f ht hp hmem hw => ?_⟩⟩
  · simp [isGenericGetattribute, ht]
  · have key := slotdefs_getattro_wrapper p hmem hw
    simp only [isGenericGetattribute, ht, beq_self_eq_true, Bool.true_and, hp]
    split
    · rename_i o b heq
      simp only [Option.some.injEq, Payload.wrapperDescr.injEq] at heq
      obtain ⟨-, rfl, rfl⟩ := heq
      simp [key]
    · rename_i hne
      constructor
      · intro h; cases h
      · rintro ⟨-, rfl⟩
        exact absurd rfl (hne owner p)

/-! ## The instance dict of the generic lookup -/

/-- **The dict `_PyObject_GenericGetAttrWithDict` reads, exactly** (`instDictGet`, and
`instDictAddr` on ordinary objects). `Objects/object.c:1935-1971`, with `dict == NULL`: the dict is
the managed dict when the type has `Py_TPFLAGS_INLINE_VALUES` or `Py_TPFLAGS_MANAGED_DICT`, and
otherwise `*_PyObject_ComputedDictPointer(obj)`, which is NULL when `tp_dictoffset == 0`
(`:1580-1582`). A found name is the result; NULL or a missing name falls through. The statement
holds for every world and name:
* `tp_dictoffset == 0` on `type(v)`: no dict, nothing found. Every type with a managed dict has
  `tp_dictoffset == -1` (`Objects/typeobject.c:9562-9570`, set at `:4754-4756`), so this covers
  both `_PyObject_GetDictPtr` branches (`Objects/object.c:1609-1623`).
* a value with no heap cell (`None`, `bool`, `int`, `float`, `str`, `tuple`): no dict.
* an ordinary object: `instDictAddr` is its dict field (the managed dict or the `tp_dictoffset`
  slot); with a dict pointer, no dict yet finds nothing, and a dict is looked up for `n`.
* a type object whose metatype has a dict pointer (`type`'s `tp_dictoffset` is
  `offsetof(PyTypeObject, tp_dict)`, `typeobject.c:7384`, which every metaclass inherits): a heap
  type's own namespace, never its bases' (`D.inherited` is missing on 3.15.2), and nothing for a
  static builtin type, whose `tp_dict` field `set_tp_dict` leaves NULL (`:569-580`):
  `object.__getattribute__(int, 'bit_length')` raises on 3.15.2.

Type invariants (not hypotheses): an object's dict field, when set, holds a dict (`__dict__`
assignment requires one; an ill-formed world is left unconstrained by the third clause), and a
type cell that is not `heap` is a static builtin type (true of every type `bootstrap` and
`typeNewImpl` build; static types of third-party extensions are out of scope). Scope:
the address arithmetic of a negative `tp_dictoffset` (`object.c:1584-1595`) only locates the
slot, which the model names directly; inline values (`:1936-1949`) are the same name-to-value
map as the dict they materialise into; the model's dicts compare keys by identity, so the
`rc < 0` path of `PyDict_GetItemRef` (`:1972-1979`) does not arise; and the materialisation's
`MemoryError` is out of scope.

Wrong-function test (each fails the statement; checked mechanically against concrete worlds):
`fun _ _ _ => none` misses an instance attribute and a heap class's own attribute; the definition
before PR #15 (`none` for every type object) misses the heap class's attribute; reading a type
cell's dict without the `heap` test finds `bit_length` on a static `int`; dropping the
`hasDictPtr` test reads a dict on an object whose type has `tp_dictoffset == 0`; reading the
type's MRO (`findInMro`) instead of its own dict finds a base's attribute; and an
`instDictAddr` of `fun _ _ => none` misses an existing instance dict. -/
def InstDictGetExact : Prop :=
  ∀ (w : World) (n : Name),
    (∀ v : Val, (tdata w (typeOf w v)).dictoffset = 0 → instDictGet w v n = none) ∧
    (∀ v : Val, (∀ a, v ≠ .obj a) → instDictGet w v n = none) ∧
    (∀ (a : Addr) (o : Obj), w.get a = .val o →
      instDictAddr w (.obj a) = o.dict ∧
      ((tdata w o.cls).dictoffset ≠ 0 →
        (o.dict = none → instDictGet w (.obj a) n = none) ∧
        (∀ da es, o.dict = some da → dictOf w (.obj da) = some es →
          instDictGet w (.obj a) n = dictLookup es (.str n)))) ∧
    (∀ (a cls : Addr) (t : TypeData), w.get a = .ty cls t → (tdata w cls).dictoffset ≠ 0 →
      instDictGet w (.obj a) n = if t.heap then NameDict.get? t.dict n else none)

theorem instDictGetExact_proven : InstDictGetExact := by
  intro w n
  refine ⟨fun v h => ?_, fun v hv => ?_, fun a o ha => ⟨?_, fun hd => ⟨fun hn => ?_,
    fun da es hda hes => ?_⟩⟩, fun a cls t ha hd => ?_⟩
  · simp [instDictGet, hasDictPtr, h]
  · cases v with
    | obj a => exact absurd rfl (hv a)
    | _ => unfold instDictGet; split <;> rfl
  · simp [instDictAddr, ha]
  · simp [instDictGet, hasDictPtr, typeOf, ha, hd, instDictAddr, hn]
  · simp [instDictGet, hasDictPtr, typeOf, ha, hd, instDictAddr, hda, hes]
  · simp [instDictGet, hasDictPtr, typeOf, ha, hd, instDictAddr]

/-! ## `do_super_lookup`, `super_getattro` -/

/-- **`do_super_lookup`, every branch.** `Objects/typeobject.c:12741-12790`, for any `su` (the
`super` object, or NULL when `_PySuper_Lookup` calls it) and either `method`:
* nothing to look in (no object type: an unbound `super`) or nothing found after `su->type` in the
  MRO of the object's type goes to `skip`: the generic attribute lookup on `su`, or, for a NULL
  `su`, on a new `super(su_type, su_obj)` made by calling `super` (`:12776-12782`), whose exception
  propagates before any lookup; `*method` stays 0;
* a found method descriptor, when `method` is asked for, is the result unbound with `*method = 1`;
* otherwise a found value without `__get__` is returned as it is, and one with `__get__` is bound
  with `obj = NULL` for a class-bound `super` (`su_obj == su_obj_type`, `:12761-12765`) and
  `obj = su_obj` otherwise, `type = su_obj_type`; that result (or exception) is final, `*method`
  0. -/
def DoSuperLookupExact : Prop :=
  ∀ (rt : Rt) (su : Option Val) (suType : Addr) (suObj : Option Val) (suObjType : Option Addr)
    (n : Name) (method : Bool) (w : World),
    ((suObjType = none ∨ ∃ ot, suObjType = some ot ∧ superLookupDescr w suType ot n = none) →
      (∀ s, su = some s →
        (∀ r w1, genericGetAttr rt s n w = .ok r w1 →
          doSuperLookupM rt su suType suObj suObjType n method w = .ok (r, false) w1) ∧
        (∀ e w1, genericGetAttr rt s n w = .err e w1 →
          doSuperLookupM rt su suType suObj suObjType n method w = .err e w1)) ∧
      (su = none →
        (∀ e w1, rt.call (.obj B.super) [.obj suType, suObj.getD .none] [] w = .err e w1 →
          doSuperLookupM rt su suType suObj suObjType n method w = .err e w1) ∧
        (∀ s w1, rt.call (.obj B.super) [.obj suType, suObj.getD .none] [] w = .ok s w1 →
          (∀ r w2, genericGetAttr rt s n w1 = .ok r w2 →
            doSuperLookupM rt su suType suObj suObjType n method w = .ok (r, false) w2) ∧
          (∀ e w2, genericGetAttr rt s n w1 = .err e w2 →
            doSuperLookupM rt su suType suObj suObjType n method w = .err e w2)))) ∧
    (∀ ot res, suObjType = some ot → superLookupDescr w suType ot n = some res →
      (method = true → (tdata w (typeOf w res)).methodDescriptor = true →
        doSuperLookupM rt su suType suObj suObjType n method w = .ok (res, true) w) ∧
      ((method && (tdata w (typeOf w res)).methodDescriptor) = false →
        (slotOf w (typeOf w res) .tp_descr_get = none →
          doSuperLookupM rt su suType suObj suObjType n method w = .ok (res, false) w) ∧
        (∀ f, slotOf w (typeOf w res) .tp_descr_get = some f →
          (∀ r w1, callDescrGet rt f res (superBindObj suObj ot) (some (.obj ot)) w = .ok r w1 →
            doSuperLookupM rt su suType suObj suObjType n method w = .ok (r, false) w1) ∧
          (∀ e w1, callDescrGet rt f res (superBindObj suObj ot) (some (.obj ot)) w = .err e w1 →
            doSuperLookupM rt su suType suObj suObjType n method w = .err e w1))))

theorem doSuperLookupExact_proven : DoSuperLookupExact := by
  intro rt su suType suObj suObjType n method w
  refine ⟨fun hskip => ⟨fun s hs => ?_, fun hs => ?_⟩, fun ot res hot hl => ⟨fun hm hd => ?_, fun hmd => ?_⟩⟩
  · subst hs
    rcases hskip with h | ⟨ot, h, hl⟩
    · refine ⟨fun r w1 hg => ?_, fun e w1 hg => ?_⟩ <;> simp [doSuperLookupM, h, hg]
    · refine ⟨fun r w1 hg => ?_, fun e w1 hg => ?_⟩ <;> simp [doSuperLookupM, h, hl, hg]
  · subst hs
    rcases hskip with h | ⟨ot, h, hl⟩
    · refine ⟨fun e w1 hc => ?_, fun s w1 hc => ⟨fun r w2 hg => ?_, fun e w2 hg => ?_⟩⟩
      · simp [doSuperLookupM, h, hc]
      · simp [doSuperLookupM, h, hc, hg]
      · simp [doSuperLookupM, h, hc, hg]
    · refine ⟨fun e w1 hc => ?_, fun s w1 hc => ⟨fun r w2 hg => ?_, fun e w2 hg => ?_⟩⟩
      · simp [doSuperLookupM, h, hl, hc]
      · simp [doSuperLookupM, h, hl, hc, hg]
      · simp [doSuperLookupM, h, hl, hc, hg]
  · subst hm; simp [doSuperLookupM, hot, hl, hd]
  · refine ⟨fun hg => ?_, fun f hg => ⟨fun r w1 hc => ?_, fun e w1 hc => ?_⟩⟩
    · simp only [doSuperLookupM, M.bind_app, getW_app, hot, hl, hmd, Bool.false_eq_true, ite_false, hg]
      rfl
    · simp only [doSuperLookupM, M.bind_app, getW_app, hot, hl, hmd, Bool.false_eq_true, ite_false, hg, hc]
      rfl
    · simp only [doSuperLookupM, M.bind_app, getW_app, hot, hl, hmd, Bool.false_eq_true, ite_false, hg, hc]

/-- **`_PySuper_Lookup`.** `Objects/typeobject.c:12874-12883`: `supercheck(su_type, su_obj)` first,
its exception propagating; then `do_super_lookup` with a NULL `su`, the object and the type
`supercheck` gave, so when nothing is found `supercheck` runs a second time inside the
temporary `super(su_type, su_obj)` (`DoSuperLookupExact`). -/
def PySuperLookupExact : Prop :=
  ∀ (rt : Rt) (suType : Addr) (suObj : Val) (n : Name) (method : Bool) (w : World),
    (∀ e w1, supercheck rt suType suObj w = .err e w1 → pySuperLookup rt suType suObj n method w = .err e w1) ∧
    (∀ ot w1, supercheck rt suType suObj w = .ok ot w1 →
      pySuperLookup rt suType suObj n method w = doSuperLookupM rt none suType (some suObj) (some ot) n method w1)

theorem pySuperLookupExact_proven : PySuperLookupExact := by
  intro rt suType suObj n method w
  refine ⟨fun e w1 h => ?_, fun ot w1 h => ?_⟩ <;> simp [pySuperLookup, h]

/-- **`super_getattro`, every branch.** `Objects/typeobject.c:12792-12805`: the name `__class__`
goes to the generic lookup on the `super` object itself (so `super().__class__` is `super`);
any other name goes to `do_super_lookup` with the object's three fields, which for an
uninitialised `super` (NULL type) is the generic lookup too. -/
def SuperGetattroExact : Prop :=
  ∀ (rt : Rt) (self : Val) (n : Name) (w : World),
    (n = "__class__" → superGetattro rt self n w = genericGetAttr rt self n w) ∧
    (n ≠ "__class__" →
      (∀ ty o ot, payloadOf w self = some (.super (some ty) o ot) →
        superGetattro rt self n w = doSuperLookup rt self ty o ot n w) ∧
      (∀ o ot, payloadOf w self = some (.super none o ot) → superGetattro rt self n w = genericGetAttr rt self n w))

theorem superGetattroExact_proven : SuperGetattroExact := by
  intro rt self n w
  refine ⟨fun h => by subst h; simp [superGetattro], fun h => ⟨fun ty o ot hp => ?_, fun o ot hp => ?_⟩⟩
  · have : (n == "__class__") = false := by simpa using h
    simp [superGetattro, this, hp]
  · have : (n == "__class__") = false := by simpa using h
    simp [superGetattro, this, hp]

/-- **`supercheck`, every branch.** `Objects/typeobject.c:12807-12871`:
* a class `obj` that is a subclass of `type` is the answer (class-method `super`);
* an instance whose type is a subclass of `type` gives its type;
* otherwise `obj.__class__` is looked up (its exception propagates), and a class other than
  `type(obj)` that is a subclass of `type` is the answer (a proxy);
* otherwise "super(type, obj): obj (%s %.200s) is not an instance or subtype of type (%.200s).",
  with "type" and the class name for a class and "instance of" and the type name otherwise. -/
def SupercheckExact : Prop :=
  ∀ (rt : Rt) (ty : Addr) (obj : Val) (w : World),
    (∀ oa, asType w obj = some oa → isSubtype w oa ty = true → supercheck rt ty obj w = .ok oa w) ∧
    ((∀ oa, asType w obj = some oa → isSubtype w oa ty = false) →
      (isSubtype w (typeOf w obj) ty = true → supercheck rt ty obj w = .ok (typeOf w obj) w) ∧
      (isSubtype w (typeOf w obj) ty = false →
        (∀ e w1, rt.getOptionalAttr obj "__class__" w = .err e w1 → supercheck rt ty obj w = .err e w1) ∧
        (∀ c ca w1, rt.getOptionalAttr obj "__class__" w = .ok (some c) w1 → asType w1 c = some ca →
          ca ≠ typeOf w1 obj → isSubtype w1 ca ty = true → supercheck rt ty obj w = .ok ca w1) ∧
        (∀ r w1, rt.getOptionalAttr obj "__class__" w = .ok r w1 →
          (r = none ∨ ∃ c, r = some c ∧ (asType w1 c = none ∨
            ∃ ca, asType w1 c = some ca ∧ (ca = typeOf w1 obj ∨ isSubtype w1 ca ty = false))) →
          supercheck rt ty obj w =
            (typeErr s!"super(type, obj): obj ({(match asType w1 obj with
                | some oa => ("type", tpName w1 oa)
                | none => ("instance of", typeName w1 obj)).1} {trunc 200 (match asType w1 obj with
                | some oa => ("type", tpName w1 oa)
                | none => ("instance of", typeName w1 obj)).2}) is not an instance or subtype of type ({trunc 200 (tpName w1 ty)})." : M Addr) w1)))

/-- The slow part of `supercheck` (`:12838-12868`), for the proof. -/
def supercheckSlow (rt : Rt) (ty : Addr) (obj : Val) : M Addr := do
  let cattr ← rt.getOptionalAttr obj "__class__"
  let w ← getW
  match cattr with
  | some c =>
    match asType w c with
    | some ca =>
      if ca != typeOf w obj && isSubtype w ca ty then return ca
    | none => pure ()
  | none => pure ()
  let (kind, nm) := match asType w obj with
    | some oa => ("type", tpName w oa)
    | none => ("instance of", typeName w obj)
  typeErr s!"super(type, obj): obj ({kind} {trunc 200 nm}) is not an instance or subtype of type ({trunc 200 (tpName w ty)})."

theorem supercheck_slow (rt : Rt) (ty : Addr) (obj : Val) (w : World)
    (hno : ∀ oa, asType w obj = some oa → isSubtype w oa ty = false)
    (hs : isSubtype w (typeOf w obj) ty = false) :
    supercheck rt ty obj w = supercheckSlow rt ty obj w := by
  cases ha : asType w obj with
  | none => simp only [supercheck, M.bind_app, getW_app, ha, hs, Bool.false_eq_true, ite_false]; rfl
  | some oa =>
    simp only [supercheck, M.bind_app, getW_app, ha, hno oa ha, hs, Bool.false_eq_true, ite_false]; rfl

theorem supercheckExact_proven : SupercheckExact := by
  intro rt ty obj w
  refine ⟨fun oa ha hs => by simp [supercheck, ha, hs], fun hno => ⟨fun hs => ?_, fun hs => ⟨fun e w1 he => ?_,
    fun c ca w1 he hc hne hsub => ?_, fun r w1 he hr => ?_⟩⟩⟩
  · cases ha : asType w obj with
    | none => simp [supercheck, ha, hs]
    | some oa => simp [supercheck, ha, hno oa ha, hs]
  · rw [supercheck_slow rt ty obj w hno hs]; simp [supercheckSlow, he]
  · rw [supercheck_slow rt ty obj w hno hs]
    have hne' : (ca != typeOf w1 obj) = true := by simpa using hne
    simp [supercheckSlow, he, hc, hne', hsub, hne]
  · rw [supercheck_slow rt ty obj w hno hs]
    rcases hr with rfl | ⟨c, rfl, hc⟩
    · simp [supercheckSlow, he, typeErr, raiseC]
    · rcases hc with hc | ⟨ca, hc, hc2⟩
      · simp [supercheckSlow, he, hc, typeErr, raiseC]
      · rcases hc2 with hc2 | hc2
        · simp [supercheckSlow, he, hc, hc2, typeErr, raiseC]
        · simp [supercheckSlow, he, hc, hc2, typeErr, raiseC]

/-! ## `_Py_type_getattro_stackref` -/

/-- **`type.__getattribute__`, every branch.** `Objects/typeobject.c:6620-6738`, for a class `C`
with metaclass `M` and a name `n`:
* a data descriptor for `n` on `M` wins: its `__get__(C, M)` is the result (`:6660-6670`);
* otherwise `n` in the MRO of `C`: bound by its `__get__(None, C)` if it has one, returned as it
  is otherwise (`:6672-6701`), so `C.x` with `x = 1` in the class body is `1`;
* otherwise a non-data descriptor on `M` is bound by `__get__(C, M)`, and a plain attribute of `M`
  is returned (`:6704-6721`);
* otherwise nothing with `suppress`, else `AttributeError("type object '%.100s' has no attribute
  '%U'")` (`:6724-6731`).
Exceptions from a `__get__` propagate. -/
def TypeGetattroExact : Prop :=
  ∀ (rt : Rt) (c : Addr) (n : Name) (suppress : Bool) (w : World),
    let mt := typeOf w (.obj c)
    (∀ m g, findInMro w mt n = some m → slotOf w (typeOf w m) .tp_descr_get = some g → isDataDescr w m = true →
      typeGetattroImpl rt (.obj c) n suppress w = (some <$> callDescrGet rt g m (some (.obj c)) (some (.obj mt))) w) ∧
    ((∀ m g, findInMro w mt n = some m → slotOf w (typeOf w m) .tp_descr_get = some g → isDataDescr w m = false) →
      (∀ a lg, findInMro w c n = some a → slotOf w (typeOf w a) .tp_descr_get = some lg →
        typeGetattroImpl rt (.obj c) n suppress w = (some <$> callDescrGet rt lg a none (some (.obj c))) w) ∧
      (∀ a, findInMro w c n = some a → slotOf w (typeOf w a) .tp_descr_get = none →
        typeGetattroImpl rt (.obj c) n suppress w = .ok (some a) w) ∧
      (findInMro w c n = none →
        (∀ m g, findInMro w mt n = some m → slotOf w (typeOf w m) .tp_descr_get = some g →
          typeGetattroImpl rt (.obj c) n suppress w = (some <$> callDescrGet rt g m (some (.obj c)) (some (.obj mt))) w) ∧
        (∀ m, findInMro w mt n = some m → slotOf w (typeOf w m) .tp_descr_get = none →
          typeGetattroImpl rt (.obj c) n suppress w = .ok (some m) w) ∧
        (findInMro w mt n = none →
          (suppress = true → typeGetattroImpl rt (.obj c) n suppress w = .ok none w) ∧
          (suppress = false → typeGetattroImpl rt (.obj c) n suppress w =
            (attrErr s!"type object '{trunc 100 (tpName w c)}' has no attribute '{n}'" : M (Option Val)) w))))

theorem typeGetattroExact_proven : TypeGetattroExact := by
  intro rt c n suppress w mt
  refine ⟨fun m g hm hg hd => ?_, fun hnd => ⟨fun a lg ha hl => ?_, fun a ha hl => ?_, fun ha => ⟨fun m g hm hg => ?_,
    fun m hm hg => ?_, fun hm => ⟨fun hs => ?_, fun hs => ?_⟩⟩⟩⟩
  · simp [typeGetattroImpl, mt, hm, hg, hd, Functor.map, M.bind, M.pure]
  · cases hm : findInMro w mt n with
    | none => simp [typeGetattroImpl, mt, hm, ha, hl, Functor.map, M.bind, M.pure] at hm ⊢
    | some m =>
      cases hg : slotOf w (typeOf w m) .tp_descr_get with
      | none => simp [typeGetattroImpl, mt, hm, hg, ha, hl, Functor.map, M.bind, M.pure] at hm ⊢
      | some g =>
        have := hnd m g hm hg
        simp [typeGetattroImpl, mt, hm, hg, this, ha, hl, Functor.map, M.bind, M.pure] at hm ⊢
  · cases hm : findInMro w mt n with
    | none => simp [typeGetattroImpl, mt, hm, ha, hl] at hm ⊢
    | some m =>
      cases hg : slotOf w (typeOf w m) .tp_descr_get with
      | none => simp [typeGetattroImpl, mt, hm, hg, ha, hl] at hm ⊢
      | some g =>
        have := hnd m g hm hg
        simp [typeGetattroImpl, mt, hm, hg, this, ha, hl] at hm ⊢
  · have := hnd m g hm hg
    simp [typeGetattroImpl, mt, hm, hg, this, ha, Functor.map, M.bind, M.pure] at hm ⊢
  · simp [typeGetattroImpl, mt, hm, hg, ha] at hm ⊢
  · simp [typeGetattroImpl, mt, hm, ha, hs] at hm ⊢
  · simp [typeGetattroImpl, mt, hm, ha, hs, attrErr, raiseC] at hm ⊢

/-! ## `type_ready_set_hash` -/

/-- **`type_ready_set_hash`, every branch.** `Objects/typeobject.c:9428-9449`: a type with a
`tp_hash` is left alone; a type without one whose dict has `__hash__` (every class body that
defines `__hash__`, since `inherit_slots` leaves `tp_hash` NULL then) is left alone too, so that
`__hash__` is kept; otherwise `__hash__ = None` goes into the dict and `tp_hash` becomes
`PyObject_HashNotImplemented`, and nothing else changes. (The dict has string keys, so
`PyDict_Contains` cannot fail.) -/
def TypeReadySetHashExact : Prop :=
  ∀ (t : Addr) (w : World),
    ((slotOf w t .tp_hash).isSome = true → typeReadySetHash t w = .ok () w) ∧
    (slotOf w t .tp_hash = none → NameDict.contains (tdata w t).dict "__hash__" = true →
      typeReadySetHash t w = .ok () w) ∧
    (∀ c d, slotOf w t .tp_hash = none → NameDict.contains (tdata w t).dict "__hash__" = false →
      w.get t = .ty c d →
      typeReadySetHash t w = .ok () (w.setCell t (.ty c { d with
        dict := NameDict.set d.dict "__hash__" .none
        slots := setSlot d.slots .tp_hash (some .hashNotImpl) })))

theorem typeReadySetHashExact_proven : TypeReadySetHashExact := by
  intro t w
  refine ⟨fun h => ?_, fun h hc => ?_, fun c d h hc hg => ?_⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    simp [typeReadySetHash, hx]
  · simp [typeReadySetHash, h, hc]
  · simp [typeReadySetHash, h, hc, modType, hg]

end PyLean.TypeObj
