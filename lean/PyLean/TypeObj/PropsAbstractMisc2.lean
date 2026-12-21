import PyLean.TypeObj.PropsAbstractSeq2
import PyLean.TypeObj.PropsSlots

/-!
`PyObject_Format`, `PyObject_LengthHint` with `_PyObject_HasLen`, `PyObject_SetItem` and
`PyObject_DelItem`, `PyIter_Check` with `PyIter_NextItem`, and `PyAIter_Check` with
`PyObject_GetAIter`, every branch (`Objects/abstract.c`).

Every theorem is over every `rt`: `__format__`, `__str__`, `__len__`, `__length_hint__`,
`__setitem__`, `__delitem__`, `__index__`, `__next__` and `__aiter__` are arbitrary user code
that may raise, re-enter and change the world.
-/

namespace PyLean.TypeObj

/-! ## `PyObject_Format` -/

theorem mbind_app' {α β : Type} (x : M α) (f : α → M β) (w : World) :
    M.bind x f w = match x w with
      | .ok a w' => f a w'
      | .err e w' => .err e w' := rfl

/-- `catchMatch cls (some <$> x) (pure none)`: `x`'s value, or `none` when it raised `cls` (or a
subclass), other exceptions passed on. -/
theorem catchSome_app {α : Type} (cls : Addr) (x : M α) (w : World) :
    catchMatch cls (some <$> x) (pure none) w =
      match x w with
      | .ok a w1 => .ok (some a) w1
      | .err e w1 => if excMatches w1 e cls then .ok none w1 else .err e w1 := by
  simp only [catchMatch, tryM_app, Functor.map, mbind_app']
  cases x w with
  | ok a w1 => rfl
  | err e w1 =>
    simp only [M.bind_app, getW_app]
    by_cases hm : excMatches w1 e cls = true <;> simp [hm]

/-- **`PyObject_Format`, every branch** (`Objects/abstract.c:852-909`). A spec that is not a `str`
is the `SystemError` `Format specifier must be a string, not <type>`. With no spec or an empty one,
an exact `str` is returned as it is and an exact `int` is `PyObject_Str` of it (its error, the
4300-digit limit, propagating). Everything else, including a `str` or `int` subclass and any
non-empty spec, goes to `__format__` looked up on the type: a failed lookup propagates; none is
the `TypeError` `Type <type> doesn't define __format__` (name read after the lookup); it is called
with the spec object (`''` for `NULL`), its exception propagates, and a result that is not a
`str` (or subclass) is the `TypeError` `<T>.__format__() must return a str, not <U>`. -/
def FormatExact : Prop :=
  ∀ (rt : Rt) (obj : Val) (spec : Option Val) (w : World),
    pyFormat rt obj spec w =
      (match formatSpecText w spec with
      | none => .err (.exc B.SystemError
          ("Format specifier must be a string, not " ++ trunc 200 (typeName w (spec.getD .none)))
          none) w
      | some t =>
        match t == "", obj with
        | true, .str _ => .ok obj w
        | true, .int _ =>
          match rt.str obj w with
          | .ok s w1 => .ok (.str s) w1
          | .err e w1 => .err e w1
        | _, _ => pyFormatSlow rt obj spec w) ∧
    pyFormatSlow rt obj spec w =
      match lookupSpecial rt obj "__format__" w with
      | .err e w1 => .err e w1
      | .ok none w1 => .err (.exc B.TypeError
          ("Type " ++ trunc 100 (typeName w1 obj) ++ " doesn't define __format__") none) w1
      | .ok (some m) w1 =>
        match rt.call m [spec.getD (.str "")] [] w1 with
        | .err e w2 => .err e w2
        | .ok r w2 =>
          match strOf w2 r with
          | some _ => .ok r w2
          | none => .err (.exc B.TypeError (objFQN w2 obj ++
              ".__format__() must return a str, not " ++ objFQN w2 r) none) w2

theorem formatExact_proven : FormatExact := by
  intro rt obj spec w
  refine ⟨?_, ?_⟩
  · simp only [pyFormat, M.bind_app, getW_app]
    cases formatSpecText w spec with
    | none => simp [systemErr, raiseC]
    | some t =>
      simp only
      cases (t == "") <;> cases obj <;>
        first | rfl | (simp only [M.bind_app]; cases rt.str _ w <;> rfl) | simp
  · simp only [pyFormatSlow, M.bind_app]
    cases lookupSpecial rt obj "__format__" w with
    | err e w1 => rfl
    | ok m w1 =>
      cases m with
      | none => simp [typeErr, raiseC]
      | some m =>
        simp only [M.bind_app]
        cases rt.call m [spec.getD (.str "")] [] w1 with
        | err e w2 => rfl
        | ok r w2 =>
          simp only [getW_app]
          cases strOf w2 r <;> simp [typeErr, raiseC]

/-! ## `PyObject_LengthHint` -/

/-- **`PyObject_LengthHint` and `_PyObject_HasLen`, every branch** (`Objects/abstract.c:82-152`).
`_PyObject_HasLen` is `sq_length` or `mp_length` through non-NULL structs. With a length,
`PyObject_Length` answers, and only a `TypeError` (or subclass) from it falls through; any other
error propagates. Then `__length_hint__` on the type: a failed lookup propagates; none is the
default; its call raising a `TypeError` (or subclass) is the default, another exception
propagates; `NotImplemented` is the default; a non-`int` is the `TypeError`
`<T>.__length_hint__() must return an int, not <U>`; past `Py_ssize_t` the `OverflowError`; a
negative value the `ValueError` `<T>.__length_hint__() must return a non-negative int`. -/
def LengthHintExact : Prop :=
  ∀ (rt : Rt) (o : Val) (dflt : Int) (w : World),
    hasLen w o = (hasGroup w (typeOf w o) .sequence && (slotOf w (typeOf w o) .sq_length).isSome ||
      hasGroup w (typeOf w o) .mapping && (slotOf w (typeOf w o) .mp_length).isSome) ∧
    pyLengthHint rt o dflt w =
      (if hasLen w o then
        match pyObjectSize rt o w with
        | .ok r w1 => .ok r w1
        | .err e w1 => if excMatches w1 e B.TypeError then lengthHintTail rt o dflt w1 else .err e w1
      else lengthHintTail rt o dflt w) ∧
    lengthHintTail rt o dflt w =
      match lookupSpecial rt o "__length_hint__" w with
      | .err e w2 => .err e w2
      | .ok none w2 => .ok dflt w2
      | .ok (some hint) w2 =>
        match rt.call hint [] [] w2 with
        | .err e w3 => if excMatches w3 e B.TypeError then .ok dflt w3 else .err e w3
        | .ok .notImpl w3 => .ok dflt w3
        | .ok result w3 =>
          match intOf w3 result with
          | none => .err (.exc B.TypeError (objFQN w3 o ++
              ".__length_hint__() must return an int, not " ++ objFQN w3 result) none) w3
          | some i =>
            if !inSsize i then
              .err (.exc B.OverflowError "Python int too large to convert to C ssize_t" none) w3
            else if i < 0 then .err (.exc B.ValueError (objFQN w3 o ++
              ".__length_hint__() must return a non-negative int") none) w3
            else .ok i w3

theorem lengthHintExact_proven : LengthHintExact := by
  intro rt o dflt w
  refine ⟨?_, ?_, ?_⟩
  · unfold hasLen slotIn
    cases h1 : hasGroup w (typeOf w o) .sequence <;> cases h2 : hasGroup w (typeOf w o) .mapping <;>
      simp [h1, h2, Slot.group]
  · simp only [pyLengthHint, M.bind_app, getW_app]
    cases hasLen w o with
    | false => rfl
    | true =>
      simp only [ite_true, M.bind_app, catchSome_app]
      cases pyObjectSize rt o w with
      | ok r w1 => rfl
      | err e w1 =>
        by_cases hm : excMatches w1 e B.TypeError = true <;> simp [hm]
  · simp only [lengthHintTail, M.bind_app]
    cases lookupSpecial rt o "__length_hint__" w with
    | err e w2 => rfl
    | ok h w2 =>
      cases h with
      | none => rfl
      | some hint =>
        simp only [M.bind_app, catchSome_app]
        cases rt.call hint [] [] w2 with
        | err e w3 =>
          by_cases hm : excMatches w3 e B.TypeError = true <;> simp [hm]
        | ok r w3 =>
          simp only
          cases r
          all_goals first
            | rfl
            | (simp only [getW_app]
               cases hi : intOf w3 _ with
               | none => simp [hi, typeErr, raiseC]
               | some i =>
                 by_cases h1 : inSsize i = true
                 · by_cases h2 : i < 0 <;> simp [hi, h1, h2, valueErr, raiseC]
                 · simp [hi, h1, overflowErr, raiseC])

/-! ## `PyObject_SetItem`, `PyObject_DelItem` -/

/-- **`PyObject_SetItem` and `PyObject_DelItem`, every branch** (`Objects/abstract.c:235-301`;
`value = none` is deletion). `mp_ass_subscript` when the type has one, final. Otherwise, for a
type with `tp_as_sequence`: an index key (`_PyIndex_Check`) goes through
`PyNumber_AsSsize_t(key, IndexError)` (its error propagating) to `PySequence_SetItem` or
`PySequence_DelItem`; a non-index key with `sq_ass_item` is the `TypeError`
`sequence index must be integer, not '<type>'`. Anything else is the `TypeError`
`'<type>' object does not support item assignment` (or `deletion`). -/
def SetItemExact : Prop :=
  ∀ (rt : Rt) (o key : Val) (value : Option Val) (w : World),
    let verb := match value with
      | some _ => "assignment"
      | none => "deletion"
    let refuse : R Unit := .err (.exc B.TypeError
      ("'" ++ trunc 200 (typeName w o) ++ "' object does not support item " ++ verb) none) w
    (∀ f, slotIn w o .mp_ass_subscript = some f →
      pySetItem rt o key value w = callAssSubscript rt f o key value w) ∧
    (slotIn w o .mp_ass_subscript = none → hasGroup w (typeOf w o) .sequence = true →
      indexCheck w key = true →
      pySetItem rt o key value w =
        match numberAsSsize rt key (some B.IndexError) w with
        | .err e w1 => .err e w1
        | .ok i w1 => pySequenceSetItem rt o i value w1) ∧
    (slotIn w o .mp_ass_subscript = none → hasGroup w (typeOf w o) .sequence = true →
      indexCheck w key = false →
      pySetItem rt o key value w =
        if (slotIn w o .sq_ass_item).isSome then
          .err (.exc B.TypeError
            ("sequence index must be integer, not '" ++ trunc 200 (typeName w key) ++ "'") none) w
        else refuse) ∧
    (slotIn w o .mp_ass_subscript = none → hasGroup w (typeOf w o) .sequence = false →
      pySetItem rt o key value w = refuse)

theorem setItemExact_proven : SetItemExact := by
  intro rt o key value w
  refine ⟨fun f h => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 => ?_⟩
  · simp [pySetItem, h]
  · simp only [pySetItem, M.bind_app, getW_app, h1, h2, h3, ite_true]
    cases numberAsSsize rt key (some B.IndexError) w <;> rfl
  · simp only [pySetItem, M.bind_app, getW_app, h1, h2, h3, ite_true, Bool.false_eq_true,
      ite_false]
    cases (slotIn w o .sq_ass_item).isSome <;> cases value <;> simp [typeErr, raiseC]
  · simp only [pySetItem, M.bind_app, getW_app, h1, h2, Bool.false_eq_true, ite_false]
    cases value <;> simp [typeErr, raiseC]

/-! ## `PyIter_Check`, `PyIter_NextItem`, `PyAIter_Check`, `PyObject_GetAIter` -/

/-- **`PyIter_Check` and `PyIter_NextItem`, every branch.** `PyIter_Check` (`:2855-2861`) is a
`tp_iternext` that is neither `NULL` nor `_PyObject_NextNotImplemented`. `PyIter_NextItem`
(`:2899-2912`): no `tp_iternext` is the `TypeError` `expected an iterator, got '<type>'`;
otherwise the static `iternext` (`:2873-2893`): the item; exhaustion (`NULL` with no error, or a
`StopIteration`, subclasses too, which is cleared) as no item; any other exception propagated. -/
def IterNextItemExact : Prop :=
  ∀ (rt : Rt) (it : Val) (w : World),
    pyIterCheck w it = (match slotOf w (typeOf w it) .tp_iternext with
      | none => false
      | some f => f != .nextNotImpl) ∧
    (slotOf w (typeOf w it) .tp_iternext = none →
      pyIterNextItem rt it w = .err (.exc B.TypeError
        ("expected an iterator, got '" ++ typeFQN w (typeOf w it) ++ "'") none) w) ∧
    (∀ f, slotOf w (typeOf w it) .tp_iternext = some f →
      pyIterNextItem rt it w =
        match callIterNext rt f it w with
        | .ok x w1 => .ok x w1
        | .err e w1 => if excMatches w1 e B.StopIteration then .ok none w1 else .err e w1)

theorem iterNextItemExact_proven : IterNextItemExact := by
  intro rt it w
  refine ⟨?_, fun h => ?_, fun f h => ?_⟩
  · unfold pyIterCheck
    cases slotOf w (typeOf w it) .tp_iternext with
    | none => rfl
    | some f => cases f <;> rfl
  · simp [pyIterNextItem, h, typeErr, raiseC]
  · simp only [pyIterNextItem, pyIterNext, M.bind_app, getW_app, h, catchMatch, tryM_app]
    cases callIterNext rt f it w with
    | ok x w1 => rfl
    | err e w1 =>
      simp only [getW_app]
      by_cases hm : excMatches w1 e B.StopIteration = true <;> simp [hm]

/-- **`PyAIter_Check` and `PyObject_GetAIter`, every branch.** `PyAIter_Check` (`:2863-2870`) is
`tp_as_async` with an `am_anext` other than `_PyObject_NextNotImplemented`. `PyObject_GetAIter`
(`:2836-2853`): no `am_aiter` is the `TypeError` `'<type>' object is not an async iterable`;
otherwise `am_aiter` runs (`slot_am_aiter`, the only `am_aiter` of the model's types, calls
`__aiter__`), its exception propagates, and a result failing `PyAIter_Check` (read after the
call) is the `TypeError` `<T>.__aiter__() must return an async iterator, not <U>`. -/
def GetAIterExact : Prop :=
  ∀ (rt : Rt) (o : Val) (w : World),
    pyAIterCheck w o = (hasGroup w (typeOf w o) .async &&
      match slotOf w (typeOf w o) .am_anext with
      | none => false
      | some f => f != .nextNotImpl) ∧
    (slotIn w o .am_aiter = none →
      pyGetAIter rt o w = .err (.exc B.TypeError
        ("'" ++ trunc 200 (typeName w o) ++ "' object is not an async iterable") none) w) ∧
    (∀ f, slotIn w o .am_aiter = some f →
      pyGetAIter rt o w =
        match vectorcallMethod rt "__aiter__" [o] w with
        | .err e w1 => .err e w1
        | .ok it w1 =>
          if pyAIterCheck w1 it then .ok it w1
          else .err (.exc B.TypeError (objFQN w1 o ++
            ".__aiter__() must return an async iterator, not " ++ objFQN w1 it) none) w1)

theorem getAIterExact_proven : GetAIterExact := by
  intro rt o w
  refine ⟨?_, fun h => ?_, fun f h => ?_⟩
  · unfold pyAIterCheck slotIn
    cases hg : hasGroup w (typeOf w o) .async
    · simp [hg, Slot.group]
    · simp only [hg, Slot.group, ite_true, Bool.true_and]
      cases slotOf w (typeOf w o) .am_anext with
      | none => rfl
      | some f => cases f <;> rfl
  · simp [pyGetAIter, h, typeErr, raiseC]
  · simp only [pyGetAIter, M.bind_app, getW_app, h]
    cases vectorcallMethod rt "__aiter__" [o] w with
    | err e w1 => rfl
    | ok it w1 =>
      simp only [getW_app]
      cases pyAIterCheck w1 it <;> simp [typeErr, raiseC]

end PyLean.TypeObj
