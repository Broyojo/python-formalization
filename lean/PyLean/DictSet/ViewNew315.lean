import PyLean.DictSet.NewDict315
import PyLean.DictSet.Views

/-!
Making a dict view and the view slots that read its dict (CPython 3.15.2, `Objects/dictobject.c`):
`_PyDictView_New` (:6434-6454), `dict_keys_impl` (:7010-7014), `dict_items_impl` (:7122-7126),
`dict_values_impl` (:7212-7216), `dictview_len` (:6424-6431), `dictkeys_contains` (:6602-6608) and
`dictview_mapping` (:6457-6465).

A view holds a reference to its dict, not a copy: `len(v)` and `x in v` read the dict as it is when
they run. So the slots are actions on the dict (`DM`), run on its current state; `dvDict` NULL
(`none`) is the test both slots make before reading it.
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

/-- `tp_name` of the three view types (:6573, :6996, :7108). -/
def viewTypeName : ViewKind → String
  | .keys => "dict_keys"
  | .items => "dict_items"
  | .values => "dict_values"

/-- What `_PyDictView_New` is given as `dict`: NULL, or an object, with `PyAnyDict_Check` and the
name of its type. -/
inductive ViewSrc (K V : Type) where
  | null
  | obj (isAny : Bool) (tpName : String) (d : PyDict K V)

/-- `_PyDictView_New(dict, type)` (:6434-6454): NULL is `PyErr_BadInternalCall`; an object that is
neither a dict nor a frozendict is `TypeError("<view type>() requires a dict argument, not
'<type>'")`; then `PyObject_GC_New` (`alloc`), whose failure is the result; the view keeps a
reference to the dict. -/
def dictViewNew315 (kind : ViewKind) (src : ViewSrc K V) (alloc : Py Nat) : Py (View K V) :=
  match src with
  | .null => .error badInternalCall
  | .obj isAny tpName d =>
    if !isAny then
      .error (.typeError s!"{viewTypeName kind}() requires a dict argument, not '{tpName}'")
    else
      match alloc with
      | .error e => .error e
      | .ok id => .ok { kind, d, ident := id }

/-- `dict_keys_impl` (:7010-7014): `_PyDictView_New((PyObject *)self, &PyDictKeys_Type)` on the
dict or frozendict the method is bound to (`tpName` is its type's name, which the check never
reaches). -/
def dictKeysImpl (self : PyDict K V) (tpName : String) (alloc : Py Nat) : Py (View K V) :=
  dictViewNew315 .keys (.obj true tpName self) alloc

/-- `dict_items_impl` (:7122-7126): `_PyDictView_New((PyObject *)self, &PyDictItems_Type)`. -/
def dictItemsImpl (self : PyDict K V) (tpName : String) (alloc : Py Nat) : Py (View K V) :=
  dictViewNew315 .items (.obj true tpName self) alloc

/-- `dict_values_impl` (:7212-7216): `_PyDictView_New((PyObject *)self, &PyDictValues_Type)`. -/
def dictValuesImpl (self : PyDict K V) (tpName : String) (alloc : Py Nat) : Py (View K V) :=
  dictViewNew315 .values (.obj true tpName self) alloc

/-- `dictview_len` (:6424-6431): 0 for a view without a dict, otherwise `GET_USED` of the dict as
it is now. -/
def dictviewLen315 (hasDict : Bool) : DM K V Nat := fun d =>
  (.ok (if hasDict then d.used else 0), d)

/-- `dictview_mapping` (:6457-6465): `PyDictProxy_New(dv_dict)`, a read-only proxy of the view's own
dict (`proxyNew` takes the dict's address and may fail). -/
def dictviewMapping {α : Type} (v : View K V) (proxyNew : Nat → Py α) : Py α :=
  proxyNew v.d.ident

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- `dictkeys_contains` (:6602-6608): 0 for a view without a dict, otherwise `dict_contains` on the
dict as it is now (:5234-5244), which hashes, may run `__eq__`, and may raise. -/
def dictkeysContains315 (hasDict : Bool) (key : K) : DM K V Bool := fun d =>
  if !hasDict then (.ok false, d) else pyDictContains P key d

end

/-- Making a view, for every argument: `_PyDictView_New(NULL, type)` is `SystemError`, on an object
that is neither a dict nor a frozendict it is `TypeError("dict_keys() requires a dict argument, not
'list'")` (the view type's name, then the object's), before anything is allocated; a failed
allocation is the result; otherwise the view of that kind over that very dict. `d.keys()`,
`d.items()` and `d.values()` are that on the dict, each with its own view type (`dict_keys`,
`dict_items`, `dict_values`), so they fail only with the allocation. Checked on
3.15.2: `type(d.keys()).__name__` is `dict_keys`, and `d.keys().mapping` is a `mappingproxy` of `d`
(`d.keys().mapping == d`, and it sees later changes to `d`); `dictview_mapping` hands the view's own
dict to `PyDictProxy_New`. -/
def ViewNewBody : Prop :=
  ∀ (K V : Type) (kind : ViewKind) (alloc : Py Nat),
    (dictViewNew315 kind (.null : ViewSrc K V) alloc = .error badInternalCall) ∧
    (∀ tpName (d : PyDict K V), dictViewNew315 kind (.obj false tpName d) alloc =
      .error (.typeError s!"{viewTypeName kind}() requires a dict argument, not '{tpName}'")) ∧
    (∀ e tpName (d : PyDict K V), alloc = .error e →
      dictViewNew315 kind (.obj true tpName d) alloc = .error e ∧
      dictKeysImpl d tpName alloc = .error e ∧ dictItemsImpl d tpName alloc = .error e ∧
      dictValuesImpl d tpName alloc = .error e) ∧
    (∀ id tpName (d : PyDict K V), alloc = .ok id →
      dictViewNew315 kind (.obj true tpName d) alloc = .ok { kind, d, ident := id } ∧
      dictKeysImpl d tpName alloc = .ok { kind := .keys, d, ident := id } ∧
      dictItemsImpl d tpName alloc = .ok { kind := .items, d, ident := id } ∧
      dictValuesImpl d tpName alloc = .ok { kind := .values, d, ident := id }) ∧
    viewTypeName .keys = "dict_keys" ∧ viewTypeName .items = "dict_items" ∧
    viewTypeName .values = "dict_values" ∧
    (∀ {α : Type} (v : View K V) (proxyNew : Nat → Py α), dictviewMapping v proxyNew = proxyNew v.d.ident)

theorem viewNewBody_proven : ViewNewBody := by
  intro K V kind alloc
  refine ⟨rfl, fun tpName d => rfl, fun e tpName d he => ?_, fun id tpName d hid => ?_,
    rfl, rfl, rfl, fun v proxyNew => rfl⟩
  · subst he; exact ⟨rfl, rfl, rfl, rfl⟩
  · subst hid; exact ⟨rfl, rfl, rfl, rfl⟩

/-- `len(view)` and `key in d.keys()` read the dict as it is when they run, for every key protocol.
`dictview_len` is 0 without a dict and otherwise `ma_used` of the dict now, which for a well-formed
dict or frozendict, combined or split, is its number of items; reading it changes nothing.
`dictkeys_contains` is `False` without a dict, and otherwise is `key in d` (`dict_contains`) on the
dict now, the same result and the same effect on the dict: a failing `__hash__` raises (reworded by
`dict_unhashable_type`), a raising `__eq__` raises, and a `__eq__` that changes the dict changes it.
For an honest protocol and a well-formed dict, combined or split, it is whether the dict holds the
key, the dict unchanged. Checked on 3.15.2: `v = d.keys(); d[5] = 1` makes `len(v)` grow and
`5 in v` true; `[] in {}.keys()` raises `TypeError: cannot use 'list' as a dict key (unhashable type:
'list')`. -/
def ViewReadsSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (d : PyDict K V),
    dictviewLen315 false d = (.ok 0, d) ∧
    (∀ (hf : K → Int) (eqv : K → K → Bool) (isStr : K → Bool),
      (DictInv hf eqv isStr d ∨ SplitInv hf eqv isStr d) →
      dictviewLen315 true d = (.ok (dictAssoc d).length, d)) ∧
    (∀ key, dictkeysContains315 P false key d = (.ok false, d)) ∧
    (∀ key, dictkeysContains315 P true key d = dictContainsImpl315 P key d) ∧
    (∀ key e, P.hash key = .error e →
      dictkeysContains315 P true key d =
        (.error (dictUnhashableType P (P.hashEff key d).frozen key e), P.hashEff key d)) ∧
    (∀ key h e s, P.hash key = .ok h → dictLookup P key h (P.hashEff key d) = (.error e, s) →
      dictkeysContains315 P true key d = (.error e, s)) ∧
    (∀ hf eqv, Honest P hf eqv → (DictInv hf eqv P.isStr d ∨ SplitInv hf eqv P.isStr d) → ∀ key,
      dictkeysContains315 P true key d = (.ok (assocGet eqv (dictAssoc d) key).isSome, d))

theorem viewReadsSpec_proven : ViewReadsSpec := by
  intro K V _ P d
  have ci := containsImplSpec_proven K V P
  have hsame : ∀ key, dictkeysContains315 P true key d = dictContainsImpl315 P key d := by
    intro key
    simp only [dictkeysContains315, dictContainsImpl315, Bool.not_true, Bool.false_eq_true, ite_false]
    cases pyDictContains P key d with
    | mk r s => cases r with
      | error e => rfl
      | ok c => cases c <;> rfl
  refine ⟨rfl, fun hf eqv isStr hd => ?_, fun key => rfl, hsame, fun key e he => ?_,
    fun key h e s hh hl => ?_, fun hf eqv H hd key => ?_⟩
  · simp only [dictviewLen315, ite_true]
    congr 2
    rcases hd with hd | ⟨k, v, hb, w⟩
    · exact len_spec d hf eqv isStr hd
    · rw [dictAssoc_split d k v hb w, List.length_map]
      exact (live_length w).symm
  · rw [hsame]; exact ci.1 key d e he
  · rw [hsame]
    exact ci.2.1 key d h (P.hashEff key d) e s (by simp [hashKey, hh]) hl
  · rw [hsame]; exact ci.2.2 hf eqv H d hd key

end PyLean.DictSet
