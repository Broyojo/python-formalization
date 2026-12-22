import PyLean.TypeObj.PropsAbstractMisc2

/-!
Every-branch theorems for the C-API entry points of `Objects/abstract.c` modelled in
`AbstractCApi.lean`: `type_error`, `null_error`, `PyObject_Type`, the mapping protocol,
`PyObject_DelItemString`, `PySequence_List`, `PySequence_Fast` and `PyIter_Send`.

Every theorem is over every `rt` (so `__getitem__`, `__setitem__`, `__delitem__`, `__hash__`,
`__eq__`, `keys()`/`values()`/`items()`, `__iter__`, `__next__`, `send()` and
`__length_hint__` are arbitrary user code that may raise, re-enter and change the world), every
world, every pending exception and every C string.
-/

namespace PyLean.TypeObj

/-! ## Shorthands -/

/-- **`type_error`** (`Objects/abstract.c:24-28`): the `TypeError` whose message is the format
with `%.200s` replaced by the type name cut to 200 bytes, read in the current world, which is
left unchanged. The conjuncts tie the shorthand to call sites the model already had
(`PyMapping_Size`, `PyObject_GetIter`, `PySequence_GetItem`), so each of them raises exactly
this. -/
def TypeErrorExact : Prop :=
  ∀ (pre post : String) (o : Val) (w : World),
    (typeError pre post o w : R Val) =
      .err (.exc B.TypeError (pre ++ trunc 200 (typeName w o) ++ post) none) w ∧
    (∀ rt : Rt, slotIn w o .mp_length = none → slotIn w o .sq_length = none →
      pyMappingSize rt o w = typeError "object of type '" "' has no len()" o w) ∧
    (∀ rt : Rt, slotOf w (typeOf w o) .tp_iter = none → pySequenceCheck w o = false →
      pyGetIter rt o w = typeError "'" "' object is not iterable" o w) ∧
    (∀ (rt : Rt) (i : Int), slotIn w o .sq_item = none → slotIn w o .mp_subscript = none →
      pySequenceGetItem rt o i w = typeError "'" "' object does not support indexing" o w)

theorem typeErrorExact_proven : TypeErrorExact := by
  intro pre post o w
  refine ⟨?_, fun rt h1 h2 => ?_, fun rt h1 h2 => ?_, fun rt i h1 h2 => ?_⟩
  · simp [typeError, typeErr, raiseC]
  · simp [pyMappingSize, typeError, h1, h2, typeErr, raiseC]
  · simp [pyGetIter, typeError, h1, h2, typeErr, raiseC]
  · simp [pySequenceGetItem, typeError, h1, h2, typeErr, raiseC]

/-- **`null_error`** (`Objects/abstract.c:31-39`): with no exception pending, the `SystemError`
`null argument to internal routine`; with one pending, that exception, unchanged. The world is
not touched. -/
def NullErrorExact : Prop :=
  ∀ (e : PyErr) (w : World),
    (nullError none w : R Val) =
      .err (.exc B.SystemError "null argument to internal routine" none) w ∧
    (nullError (some e) w : R Val) = .err e w

theorem nullErrorExact_proven : NullErrorExact := by
  intro e w
  exact ⟨rfl, rfl⟩

/-- **`PyObject_Type`** (`Objects/abstract.c:44-54`): `NULL` is `null_error`; any object gives
its type, `Py_TYPE(o)`, with the world unchanged (no lookup of `__class__`). -/
def ObjectTypeExact : Prop :=
  ∀ (pending : Option PyErr) (v : Val) (w : World),
    pyObjectTypeC pending (some v) w = .ok (.obj (typeOf w v)) w ∧
    pyObjectTypeC pending none w = nullError pending w

theorem objectTypeExact_proven : ObjectTypeExact := by
  intro pending v w
  exact ⟨rfl, rfl⟩

/-! ## `PyUnicode_FromString` -/

/-- A run of ASCII bytes decodes to the same characters, one per byte. -/
theorem utf8StrictLoop_ascii (len : Nat) : ∀ (k : List Nat) (fuel pos : Nat) (out : List Char),
    (∀ b ∈ k, b < 128) → k.length < fuel →
    utf8StrictLoop len fuel pos k out = some (.ok (out ++ k.map Char.ofNat)) := by
  intro k
  induction k with
  | nil =>
    intro fuel pos out _ hf
    cases fuel with
    | zero => omega
    | succ f => simp [utf8StrictLoop]
  | cons b t ih =>
    intro fuel pos out hb hf
    cases fuel with
    | zero => simp at hf
    | succ f =>
      have hb0 : b < 128 := hb b (by simp)
      have hstep : UnicodeObj.utf8Step (b :: t) = .char b 1 := by
        simp [UnicodeObj.utf8Step, hb0]
      simp only [utf8StrictLoop, hstep, List.drop_one, List.tail_cons]
      rw [ih f (pos + 1) (out ++ [Char.ofNat b]) (fun x hx => hb x (by simp [hx]))
        (by simp at hf; omega)]
      simp

/-- **`PyUnicode_FromString`** as the C-string calls of `abstract.c` use it
(`Objects/unicodeobject.c:2043-2051`): ASCII text becomes the `str` of the same characters with
the world unchanged; a malformed sequence found by the `utf8_decode` loop is the
`UnicodeDecodeError('utf-8', <all the bytes>, start, end, reason)` that
`PyUnicodeDecodeError_Create` builds, raised as it is; valid text is the decoded `str`. -/
def UnicodeFromStringExact : Prop :=
  ∀ (rt : Rt) (k : List Nat) (w : World),
    ((∀ b ∈ k, b < 128) → (k.length : Int) ≤ PyLean.ssizeMax →
      unicodeFromString rt k w = .ok (.str (String.ofList (k.map Char.ofNat))) w) ∧
    (∀ cs, (k.length : Int) ≤ PyLean.ssizeMax →
      utf8StrictLoop k.length (k.length + 1) 0 k [] = some (.ok cs) →
      unicodeFromString rt k w = .ok (.str (String.ofList cs)) w) ∧
    (∀ s e r, (k.length : Int) ≤ PyLean.ssizeMax →
      utf8StrictLoop k.length (k.length + 1) 0 k [] = some (.error (s, e, r)) →
      unicodeFromString rt k w =
        match pyUnicodeDecodeErrorCreate rt "utf-8" k s e r w with
        | .ok x w1 => .err (.exc (typeOf w1 x) "" (some x)) w1
        | .err e' w1 => .err e' w1)

theorem unicodeFromStringExact_proven : UnicodeFromStringExact := by
  intro rt k w
  refine ⟨fun ha hl => ?_, fun cs hl h => ?_, fun s e r hl h => ?_⟩
  · have hn : ¬ ((k.length : Int) > PyLean.ssizeMax) := by omega
    simp only [unicodeFromString, hn, ite_false,
      utf8StrictLoop_ascii k.length k (k.length + 1) 0 [] ha (by omega), List.nil_append]
    rfl
  · have hn : ¬ ((k.length : Int) > PyLean.ssizeMax) := by omega
    simp only [unicodeFromString, hn, ite_false, h]
    rfl
  · have hn : ¬ ((k.length : Int) > PyLean.ssizeMax) := by omega
    simp only [unicodeFromString, hn, ite_false, h, M.bind_app]
    cases pyUnicodeDecodeErrorCreate rt "utf-8" k s e r w <;> rfl

/-! ## Mapping protocol -/

/-- **`PyMapping_Check`** (`Objects/abstract.c:2269-2273`): `NULL` is `0`; an object passes iff
its type has `tp_as_mapping` with `mp_subscript`. A list passes (its `mp_subscript` takes slices)
and a class with only `__len__` does not. -/
def MappingCheckExact : Prop :=
  ∀ (w : World) (v : Val),
    pyMappingCheckC w none = false ∧
    pyMappingCheckC w (some v) =
      (hasGroup w (typeOf w v) .mapping && (slotOf w (typeOf w v) .mp_subscript).isSome)

theorem mappingCheckExact_proven : MappingCheckExact := by
  intro w v
  refine ⟨rfl, ?_⟩
  simp only [pyMappingCheckC, slotIn, Slot.group]
  by_cases h : hasGroup w (typeOf w v) .mapping = true <;> simp [h]

/-- **`PyMapping_GetOptionalItem`, every branch** (`Objects/abstract.c:209-225`). An exact
`dict` or `frozendict` goes to `PyDict_GetItemRef`: the key's hash first (an exact `TypeError`
from it becomes `cannot use '<T>' as a dict key (<msg>)`, `frozendict key` for a `frozendict`,
and any other exception propagates, a `KeyError` included), then the lookup with `__eq__`; a
missing key is `0` (`none`). Anything else, a `dict` subclass included, is `PyObject_GetItem`:
its value is `1`, a `KeyError` (or subclass) is cleared into `0`, any other exception
propagates. -/
def MappingGetOptionalItemExact : Prop :=
  ∀ (rt : Rt) (obj key : Val) (w : World),
    (anyDictCheckExact w obj = false →
      pyMappingGetOptionalItemC rt obj key w =
        match pyGetItem rt obj key w with
        | .ok v w1 => .ok (some v) w1
        | .err e w1 => if excMatches w1 e B.KeyError then .ok none w1 else .err e w1) ∧
    (∀ a, obj = .obj a → anyDictCheckExact w obj = true →
      pyMappingGetOptionalItemC rt obj key w =
        match anyDictHashKey rt (typeOf w obj == B.frozendict) key w with
        | .err e w1 => .err e w1
        | .ok h w1 =>
          match dictProbe rt a key h iterFuel 0 w1 with
          | .err e w2 => .err e w2
          | .ok none w2 => .ok none w2
          | .ok (some i) w2 => .ok (((dictEntries w2 a)[i]?).map (·.2)) w2) ∧
    (∀ fr e w1, rt.hash key w = .err e w1 →
      (∀ m v, e ≠ .exc B.TypeError m v) →
      anyDictHashKey rt fr key w = .err e w1) ∧
    (∀ fr m w1, rt.hash key w = .err (.exc B.TypeError m none) w1 →
      anyDictHashKey rt fr key w = .err (.exc B.TypeError ("cannot use '" ++
        typeFQN w1 (typeOf w1 key) ++ "' as a " ++ (if fr then "frozendict" else "dict") ++
        " key (" ++ m ++ ")") none) w1)

theorem mappingGetOptionalItemExact_proven : MappingGetOptionalItemExact := by
  intro rt obj key w
  refine ⟨fun h => ?_, fun a ha h => ?_, fun fr e w1 hh hne => ?_, fun fr m w1 hh => ?_⟩
  · have hc := catchSome_app B.KeyError (pyGetItem rt obj key) w
    simp only [pyMappingGetOptionalItemC, M.bind_app, getW_app, h, Bool.false_eq_true, ite_false]
    rw [hc]
    cases pyGetItem rt obj key w <;> rfl
  · subst ha
    simp only [pyMappingGetOptionalItemC, M.bind_app, getW_app, h, ite_true, dictGetItemRef]
    cases anyDictHashKey rt (typeOf w (.obj a) == B.frozendict) key w with
    | err e w1 => rfl
    | ok hv w1 =>
      simp only [M.bind_app]
      cases dictProbe rt a key hv iterFuel 0 w1 with
      | err e w2 => rfl
      | ok r w2 => cases r <;> rfl
  · simp only [anyDictHashKey, tryM_app, hh]
    cases e with
    | exc c m v =>
      have hc : c ≠ B.TypeError := fun hc => hne m v (by rw [hc])
      simp [M.bind_app, getW_app, hc]
    | fuel => rfl
    | gap s => rfl
  · simp only [anyDictHashKey, tryM_app, hh, M.bind_app, getW_app]
    cases fr <;> simp [typeErr, raiseC]

/-- The `PyUnicode_FromString(key)` step shared by the `*String` functions: its exception
propagates, its `str` goes on to `k`. -/
def thenKey {α : Type} (rt : Rt) (key : List Nat) (k : Val → M α) (w : World) : R α :=
  match unicodeFromString rt key w with
  | .ok okey w1 => k okey w1
  | .err e w1 => .err e w1

/-- **`PyMapping_GetItemString`, `PyMapping_GetOptionalItemString`, `PyMapping_SetItemString`
and `PyObject_DelItemString`, every branch** (`Objects/abstract.c:2308-2359`, `:304-319`): a
`NULL` key (or, for `DelItemString`, a `NULL` object) is `null_error`; the key is
`PyUnicode_FromString(key)` (its `UnicodeDecodeError` propagates and nothing else runs); then
`PyObject_GetItem`, `PyMapping_GetOptionalItem`, `PyObject_SetItem` or `PyObject_DelItem` with
that `str`, in the world the decoding left. -/
def MappingStringExact : Prop :=
  ∀ (rt : Rt) (pending : Option PyErr) (o v : Val) (key : List Nat) (w : World),
    pyMappingGetItemStringC rt pending o none w = nullError pending w ∧
    pyMappingGetItemStringC rt pending o (some key) w =
      thenKey rt key (fun k => pyGetItem rt o k) w ∧
    pyMappingGetOptionalItemStringC rt pending o none w = nullError pending w ∧
    pyMappingGetOptionalItemStringC rt pending o (some key) w =
      thenKey rt key (fun k => pyMappingGetOptionalItemC rt o k) w ∧
    pyMappingSetItemStringC rt pending o none v w = nullError pending w ∧
    pyMappingSetItemStringC rt pending o (some key) v w =
      thenKey rt key (fun k => pySetItem rt o k (some v)) w ∧
    pyDelItemStringC rt pending none (some key) w = nullError pending w ∧
    pyDelItemStringC rt pending (some o) none w = nullError pending w ∧
    pyDelItemStringC rt pending none none w = nullError pending w ∧
    pyDelItemStringC rt pending (some o) (some key) w =
      thenKey rt key (fun k => pySetItem rt o k none) w

theorem mappingStringExact_proven : MappingStringExact := by
  intro rt pending o v key w
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_, rfl, rfl, rfl, ?_⟩ <;>
  · simp only [pyMappingGetItemStringC, pyMappingGetOptionalItemStringC, pyMappingSetItemStringC,
      pyDelItemStringC, thenKey, M.bind_app]
    cases unicodeFromString rt key w <;> rfl

/-- **`PyMapping_HasKeyWithError` and `PyMapping_HasKeyStringWithError`** (`Objects/abstract.c:
2362-2377`): the return code of `PyMapping_GetOptionalItem` (`...String`), `1` for a value, `0`
for a missing key (a `KeyError` cleared, or absent from an exact dict), `-1` with every other
exception propagated. -/
def MappingHasKeyWithErrorExact : Prop :=
  ∀ (rt : Rt) (pending : Option PyErr) (o k : Val) (key : Option (List Nat)) (w : World),
    pyMappingHasKeyWithErrorC rt o k w =
      (match pyMappingGetOptionalItemC rt o k w with
      | .ok r w1 => .ok r.isSome w1
      | .err e w1 => .err e w1) ∧
    pyMappingHasKeyStringWithErrorC rt pending o key w =
      (match pyMappingGetOptionalItemStringC rt pending o key w with
      | .ok r w1 => .ok r.isSome w1
      | .err e w1 => .err e w1)

theorem mappingHasKeyWithErrorExact_proven : MappingHasKeyWithErrorExact := by
  intro rt pending o k key w
  refine ⟨?_, ?_⟩
  · simp only [pyMappingHasKeyWithErrorC, M.bind_app]
    cases pyMappingGetOptionalItemC rt o k w <;> rfl
  · simp only [pyMappingHasKeyStringWithErrorC, M.bind_app]
    cases pyMappingGetOptionalItemStringC rt pending o key w <;> rfl

/-- The `rc < 0` path of the `PyMapping_HasKey*` functions: a Python exception is reported to
`sys.unraisablehook` with `msg` (one `unraisable` event naming its type) and the result is `0`;
a model gap or fuel exhaustion is not an exception and ends everything. -/
def unraisableOutcome (msg : String) (r : R Bool) : R Bool :=
  match r with
  | .ok b w1 => .ok b w1
  | .err (.exc c m v) w1 =>
    .ok false { w1 with trace := s!"unraisable {tpName w1 c}: {msg}" :: w1.trace }
  | .err e w1 => .err e w1

/-- **`PyMapping_HasKey` and `PyMapping_HasKeyString`, every branch** (`Objects/abstract.c:
2380-2427`): a `NULL` object (or, for `HasKey`, key) is `null_error` and anything else is
`PyMapping_GetOptionalItem(String)`; its `1`/`0` is the result, and every exception it raises,
`null_error`'s `SystemError` or the pending exception included, is reported as unraisable with
the function's own message and gives `0`. -/
def MappingHasKeyExact : Prop :=
  ∀ (rt : Rt) (pending : Option PyErr) (o k : Val) (key : Option (List Nat)) (w : World),
    pyMappingHasKeyC rt pending (some o) (some k) w =
      unraisableOutcome hasKeyMsg (pyMappingHasKeyWithErrorC rt o k w) ∧
    pyMappingHasKeyC rt pending none (some k) w = unraisableOutcome hasKeyMsg (nullError pending w) ∧
    pyMappingHasKeyC rt pending (some o) none w = unraisableOutcome hasKeyMsg (nullError pending w) ∧
    pyMappingHasKeyC rt pending none none w = unraisableOutcome hasKeyMsg (nullError pending w) ∧
    pyMappingHasKeyStringC rt pending (some o) key w =
      unraisableOutcome hasKeyStringMsg (pyMappingHasKeyStringWithErrorC rt pending o key w) ∧
    pyMappingHasKeyStringC rt pending none key w =
      unraisableOutcome hasKeyStringMsg (nullError pending w) ∧
    hasKeyMsg = "Exception ignored in PyMapping_HasKey(); consider using " ++
      "PyMapping_HasKeyWithError(), PyMapping_GetOptionalItem() or PyObject_GetItem()" ∧
    hasKeyStringMsg = "Exception ignored in PyMapping_HasKeyString(); consider using " ++
      "PyMapping_HasKeyStringWithError(), PyMapping_GetOptionalItemString() or " ++
      "PyMapping_GetItemString()"

theorem unraisableFalse_app (msg : String) (x : M Bool) (w : World) :
    unraisableFalse msg x w = unraisableOutcome msg (x w) := by
  simp only [unraisableFalse, tryM_app, unraisableOutcome]
  cases x w with
  | ok b w1 => rfl
  | err e w1 =>
    cases e with
    | exc c m v => simp [formatUnraisable, logEvent]
    | fuel => rfl
    | gap s => rfl

theorem mappingHasKeyExact_proven : MappingHasKeyExact := by
  intro rt pending o k key w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;>
  · simp only [pyMappingHasKeyC, pyMappingHasKeyStringC, unraisableFalse_app,
      pyMappingHasKeyWithErrorC, pyMappingHasKeyStringWithErrorC]
    try rfl

/-- **`method_output_as_list`, every branch** (`Objects/abstract.c:2433-2457`): `o.meth()`
through `PyObject_CallMethodNoArgs` (the instance dict first, as `_PyObject_GetMethod` reads it);
its exception propagates; an exact list is returned as it is (the same object); otherwise
`PyObject_GetIter` of the result, where a `TypeError` (or subclass) becomes
`<T>.<meth>() must return an iterable, not <U>` with both type names read after `GetIter` ran and
any other exception propagates; then `PySequence_List` of the iterator. -/
def MethodOutputAsListExact : Prop :=
  ∀ (rt : Rt) (o : Val) (meth : Name) (w : World),
    methodOutputAsListC rt o meth w =
      match callMethodNoArgs rt o meth w with
      | .err e w1 => .err e w1
      | .ok out w1 =>
        if typeOf w1 out == B.list then .ok out w1
        else
          match rt.getIter out w1 with
          | .ok it w2 => pySequenceListObj rt it w2
          | .err e w2 =>
            if excMatches w2 e B.TypeError then
              .err (.exc B.TypeError (objFQN w2 o ++ "." ++ meth ++
                "() must return an iterable, not " ++ objFQN w2 out) none) w2
            else .err e w2

theorem methodOutputAsListExact_proven : MethodOutputAsListExact := by
  intro rt o meth w
  simp only [methodOutputAsListC, M.bind_app]
  cases callMethodNoArgs rt o meth w with
  | err e w1 => rfl
  | ok out w1 =>
    simp only [getW_app]
    by_cases hl : (typeOf w1 out == B.list) = true
    · simp [hl]
    · simp only [hl, Bool.false_eq_true, ite_false, M.bind_app, tryM_app]
      cases rt.getIter out w1 with
      | ok it w2 => rfl
      | err e w2 =>
        simp only [M.bind_app, getW_app]
        by_cases hm : excMatches w2 e B.TypeError = true <;> simp [hm, typeErr, raiseC]

/-- The world after `PyList_New` of a list holding `xs`. -/
def pushList (w : World) (xs : List Val) : World :=
  { w with heap := w.heap.push (.val { cls := B.list, body := .list xs }) }

/-- **`PyMapping_Keys`, `PyMapping_Values`, `PyMapping_Items`, every branch**
(`Objects/abstract.c:2460-2493`): `NULL` is `null_error`; an exact `dict` or `frozendict` gives a
new list of its keys, its values, or `(key, value)` tuples, in order, with no Python code run
(`PyDict_Keys` etc., `Objects/dictobject.c:3812-3970`); anything else, a `dict` subclass
included, is `method_output_as_list(o, "keys")`, `"values"` or `"items"`. -/
def MappingViewsExact : Prop :=
  ∀ (rt : Rt) (pending : Option PyErr) (v : Val) (w : World),
    (∀ view, pyMappingViewC rt view pending none w = nullError pending w) ∧
    (anyDictCheckExact w v = true →
      let es := (anyDictOf w v).getD []
      let mk (xs : List Val) : World := pushList w xs
      pyMappingViewC rt .keys pending (some v) w = .ok (.obj w.heap.size) (mk (es.map (·.1))) ∧
      pyMappingViewC rt .values pending (some v) w = .ok (.obj w.heap.size) (mk (es.map (·.2))) ∧
      pyMappingViewC rt .items pending (some v) w =
        .ok (.obj w.heap.size) (mk (es.map fun e => .tuple [e.1, e.2]))) ∧
    (anyDictCheckExact w v = false →
      pyMappingViewC rt .keys pending (some v) w = methodOutputAsListC rt v "keys" w ∧
      pyMappingViewC rt .values pending (some v) w = methodOutputAsListC rt v "values" w ∧
      pyMappingViewC rt .items pending (some v) w = methodOutputAsListC rt v "items" w)

theorem mappingViewsExact_proven : MappingViewsExact := by
  intro rt pending v w
  refine ⟨fun view => rfl, fun h => ?_, fun h => ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;>
    · simp [pyMappingViewC, h, alloc, allocCell, pushList, DictView.item]
      rfl
  · refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [pyMappingViewC, M.bind_app, getW_app, h, Bool.false_eq_true, ite_false]
      rfl

/-! ## Sequences -/

/-- **`PySequence_List`, every branch** (`Objects/abstract.c:2081-2101`): `NULL` is
`null_error`; otherwise a new empty list is allocated and `_PyList_Extend(result, v)` runs on it
(the model's `_list_extend`: an exact list, tuple, `dict` or `dict_keys` copied, anything else
iterated after `__length_hint__`); its exception propagates; the result is the new list, never
`v` itself, even for a list. -/
def SequenceListExact : Prop :=
  ∀ (rt : Rt) (pending : Option PyErr) (v : Val) (w : World),
    pySequenceListC rt pending none w = nullError pending w ∧
    pySequenceListC rt pending (some v) w =
      let a := w.heap.size
      match listExtend rt (.obj a) a v
          { w with heap := w.heap.push (.val { cls := B.list, body := .list [] }) } with
      | .ok _ w1 => .ok (.obj a) w1
      | .err e w1 => .err e w1

theorem sequenceListExact_proven : SequenceListExact := by
  intro rt pending v w
  refine ⟨rfl, ?_⟩
  simp only [pySequenceListC, pySequenceListObj, alloc, allocCell, M.bind_app, M.pure_app]
  cases listExtend rt (.obj w.heap.size) w.heap.size v
      { w with heap := w.heap.push (.val { cls := B.list, body := .list [] }) } <;> rfl

/-- **`PySequence_Fast`, every branch** (`Objects/abstract.c:2104-2129`): `NULL` is
`null_error`; an exact list or tuple is returned as it is (identity, no Python code run);
anything else, a list or tuple subclass included, goes to `PyObject_GetIter`, a `TypeError` (or
subclass) from it is replaced by the `TypeError` with message `m` and any other exception
propagates; then `PySequence_List` of the iterator, a new list. -/
def SequenceFastExact : Prop :=
  ∀ (rt : Rt) (pending : Option PyErr) (v : Val) (m : String) (w : World),
    pySequenceFastC rt pending none m w = nullError pending w ∧
    ((typeOf w v == B.list || typeOf w v == B.tuple) = true →
      pySequenceFastC rt pending (some v) m w = .ok v w) ∧
    ((typeOf w v == B.list || typeOf w v == B.tuple) = false →
      pySequenceFastC rt pending (some v) m w =
        match rt.getIter v w with
        | .ok it w1 => pySequenceListObj rt it w1
        | .err e w1 =>
          if excMatches w1 e B.TypeError then .err (.exc B.TypeError m none) w1 else .err e w1)

theorem sequenceFastExact_proven : SequenceFastExact := by
  intro rt pending v m w
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩
  · simp only [pySequenceFastC, M.bind_app, getW_app, h, ite_true]
    rfl
  · simp only [pySequenceFastC, M.bind_app, getW_app, h, Bool.false_eq_true, ite_false, tryM_app]
    cases rt.getIter v w with
    | ok it w1 => rfl
    | err e w1 =>
      simp only [M.bind_app, getW_app]
      by_cases hm : excMatches w1 e B.TypeError = true <;> simp [hm, typeErr, raiseC]

/-! ## `PyIter_Send` -/

/-- The outcome of the fallback call of `PyIter_Send` (`Objects/abstract.c:2946-2952`): a
result is `PYGEN_NEXT`; `NULL` with no exception is `PYGEN_RETURN` with `None`; a
`StopIteration` (or subclass) is `PYGEN_RETURN` with its `value` (`None` when unset); any other
exception is `PYGEN_ERROR`. -/
def sendOutcome (r : R (Option Val)) : R SendResult :=
  match r with
  | .ok (some v) w1 => .ok (.next v) w1
  | .ok none w1 => .ok (.ret .none) w1
  | .err e w1 =>
    if excMatches w1 e B.StopIteration then
      match e with
      | .exc _ _ (some x) => .ok (.ret ((memGet (excDataOf w1 x) "value").getD .none)) w1
      | .exc _ m none => .ok (.ret (.str m)) w1
      | e => .err e w1
    else .err e w1

/-- **`PyIter_Send`, every branch** (`Objects/abstract.c:2931-2953`): a type with
`tp_as_async->am_send` answers alone, whatever it returns; otherwise, when `arg` is `None` and
`PyIter_Check(iter)`, `tp_iternext(iter)` is called directly (for a class, `__next__`), and in
every other case `iter.send(arg)` through `PyObject_CallMethodOneArg` (the instance dict first; a
missing `send` is the lookup's `AttributeError`); the outcome is `sendOutcome` of that call. -/
def IterSendExact : Prop :=
  ∀ (rt : Rt) (amSend : AmSend) (iter arg : Val) (w : World),
    (∀ f, hasGroup w (typeOf w iter) .async = true → amSend (typeOf w iter) = some f →
      pyIterSendC rt amSend iter arg w = f iter arg w) ∧
    ((hasGroup w (typeOf w iter) .async = false ∨ amSend (typeOf w iter) = none) →
      (∀ f, arg.is .none = true → slotOf w (typeOf w iter) .tp_iternext = some f →
        pyIterCheck w iter = true →
        pyIterSendC rt amSend iter arg w = sendOutcome (callIterNext rt f iter w)) ∧
      ((arg.is .none && pyIterCheck w iter) = false →
        pyIterSendC rt amSend iter arg w = sendOutcome (
          match pyGetMethod rt iter "send" w with
          | .err e w1 => .err e w1
          | .ok (m, unbound) w1 =>
            match (if unbound then rt.call m [iter, arg] [] else rt.call m [arg] []) w1 with
            | .ok r w2 => .ok (some r) w2
            | .err e w2 => .err e w2)))

theorem fetchStop_app (e : PyErr) (w : World) :
    (.ret <$> fetchStopIterationValue (some e) : M SendResult) w = sendOutcome (.err e w) := by
  simp only [Functor.map, mbind_app', fetchStopIterationValue, M.bind_app, getW_app, sendOutcome]
  by_cases hm : excMatches w e B.StopIteration = true
  · cases e with
    | exc c m v => cases v <;> simp [hm] <;> rfl
    | fuel => simp [excMatches] at hm
    | gap s => simp [excMatches] at hm
  · simp [hm]

theorem iterSendCall_app (call : M (Option Val)) (w : World) :
    sendTail call w = sendOutcome (call w) := by
  simp only [sendTail, M.bind_app, tryM_app]
  cases call w with
  | ok r w1 => cases r <;> rfl
  | err e w1 => exact fetchStop_app e w1

theorem iterSendExact_proven : IterSendExact := by
  intro rt amSend iter arg w
  refine ⟨fun f hg ha => ?_, fun hno => ⟨fun f harg hf hc => ?_, fun hc => ?_⟩⟩
  · simp [pyIterSendC, hg, ha]
  · have hn : (if hasGroup w (typeOf w iter) .async = true then amSend (typeOf w iter) else none)
        = none := by
      rcases hno with h | h <;> simp [h]
    simp only [pyIterSendC, M.bind_app, getW_app, hn, iterSendCall_app]
    simp [harg, hc, hf]
  · have hn : (if hasGroup w (typeOf w iter) .async = true then amSend (typeOf w iter) else none)
        = none := by
      rcases hno with h | h <;> simp [h]
    simp only [pyIterSendC, M.bind_app, getW_app, hn, iterSendCall_app]
    simp only [hc, Bool.false_eq_true, ite_false, M.bind_app]
    cases pyGetMethod rt iter "send" w with
    | err e w1 => rfl
    | ok p w1 =>
      obtain ⟨m, unbound⟩ := p
      cases unbound
      · simp only [Bool.false_eq_true, ite_false, M.bind_app]
        cases rt.call m [arg] [] w1 <;> rfl
      · simp only [ite_true, M.bind_app]
        cases rt.call m [iter, arg] [] w1 <;> rfl

/-- **`PyObject_CheckBuffer`** (`Objects/abstract.c:324-328`): `1` iff `bf_getbuffer` is filled;
the world is not read beyond the type, nothing runs. With `PropsAbstractNum2`'s exact
`pyObjectGetBuffer`, the C exporters (`bytes`, `bytearray`, `memoryview`) pass, a class passes iff
`__buffer__` is in its MRO, and everything else fails. -/
def CheckBufferExact : Prop :=
  ∀ (w : World) (o : Val),
    pyObjectCheckBufferC w o = true ↔ ∃ s, slotIn w o .bf_getbuffer = some s

theorem checkBufferExact_proven : CheckBufferExact := by
  intro w o
  simp [pyObjectCheckBufferC, Option.isSome_iff_exists]

/-- **`PyObject_CheckReadBuffer`, every branch** (`Objects/abstract.c:341-355`): no
`bf_getbuffer` is `0` with nothing run; otherwise `PyObject_GetBuffer`'s Python exception
(`__buffer__` raising, or returning a non-memoryview) is cleared into `0` in the world it left; a
filled view is released (`__release_buffer__` runs, its exception reported and dropped) and the
answer is `1`. -/
def CheckReadBufferExact : Prop :=
  ∀ (rt : Rt) (o : Val) (w : World),
    (slotIn w o .bf_getbuffer = none → pyObjectCheckReadBufferC rt o w = .ok false w) ∧
    (∀ s, slotIn w o .bf_getbuffer = some s →
      pyObjectCheckReadBufferC rt o w =
        match pyObjectGetBuffer rt o w with
        | .ok b w1 =>
          match pyBufferRelease rt o b w1 with
          | .ok _ w2 => .ok true w2
          | .err e w2 => .err e w2
        | .err (.exc _ _ _) w1 => .ok false w1
        | .err e w1 => .err e w1)

theorem checkReadBufferExact_proven : CheckReadBufferExact := by
  intro rt o w
  refine ⟨fun h => by simp [pyObjectCheckReadBufferC, h], fun s h => ?_⟩
  simp only [pyObjectCheckReadBufferC, M.bind_app, getW_app, h, tryM_app, Functor.map, mbind_app']
  cases pyObjectGetBuffer rt o w with
  | ok b w1 =>
    cases h2 : pyBufferRelease rt o b w1 <;>
      simp [Function.comp, M.pure, M.bind_app, h2]
  | err e w1 =>
    cases e <;> rfl

/-- **`as_read_buffer`, every branch** (`Objects/abstract.c:358-373`): a `NULL` object or
out-pointer is `null_error` before anything runs; otherwise `PyObject_GetBuffer(obj, &view,
PyBUF_SIMPLE)`'s error propagates (no `bf_getbuffer` is `a bytes-like object is required, not
'%.100s'`); a filled view gives its length after the release runs. -/
def AsReadBufferExact : Prop :=
  ∀ (rt : Rt) (pending : Option PyErr) (v : Val) (w : World),
    asReadBufferC rt pending none false w = nullError pending w ∧
    asReadBufferC rt pending (some v) true w = nullError pending w ∧
    asReadBufferC rt pending (some v) false w =
      match pyObjectGetBuffer rt v w with
      | .ok b w1 =>
        match pyBufferRelease rt v b w1 with
        | .ok _ w2 => .ok b.data.length w2
        | .err e w2 => .err e w2
      | .err e w1 => .err e w1

theorem asReadBufferExact_proven : AsReadBufferExact := by
  intro rt pending v w
  refine ⟨rfl, rfl, ?_⟩
  simp only [asReadBufferC, Bool.false_eq_true, ite_false, M.bind_app]
  cases pyObjectGetBuffer rt v w with
  | ok b w1 =>
    simp only
    cases pyBufferRelease rt v b w1 <;> rfl
  | err e w1 => rfl

end PyLean.TypeObj
