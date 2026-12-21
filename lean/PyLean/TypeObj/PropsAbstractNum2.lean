import PyLean.TypeObj.PropsAbstractInst

/-!
The conversions and the ternary operator of the number protocol in `Objects/abstract.c`, every
branch: `PyIndex_Check`, `_PyNumber_Index`, `PyNumber_Index`, `PyNumber_Long`,
`PyNumber_Float`, `PyNumber_ToBase`, `PyNumber_Check`, and `ternary_op` with `PyNumber_Power`
and `_PyNumber_PowerNoMod`.

Every theorem is over every `rt`, so `__index__`, `__int__`, `__float__`, `__pow__`/`__rpow__`
and `__repr__` are arbitrary user code that may raise, re-enter and change the world; later
steps read the world the call left, as the C code reads `Py_TYPE(x)->tp_name` after the calls.
The `DeprecationWarning` for a strict-subclass result is `warnC`: under an `"error"` filter
(`World.warnError`) it raises and the function returns `NULL`, otherwise nothing changes.
-/

namespace PyLean.TypeObj

/-! ## `PyIndex_Check`, `_PyNumber_Index`, `PyNumber_Index` -/

/-- `_PyIndex_Check` is the type's number slot `nb_index`, through a non-NULL `tp_as_number`. -/
theorem indexCheck_eq_slotIn (w : World) (v : Val) :
    indexCheck w v = (slotIn w v .nb_index).isSome := by
  unfold indexCheck slotIn
  cases h : hasGroup w (typeOf w v) .number <;> simp [h, Slot.group]

/-- **`_PyNumber_Index`, `PyNumber_Index` and `PyIndex_Check`, every branch.**
`PyIndex_Check(o)` is `tp_as_number != NULL && nb_index != NULL` (`Objects/abstract.c:1397-1401`).
`_PyNumber_Index` (`:1409-1449`): an `int` (or subclass, or `bool`) is returned as it is, with no
call; without `nb_index` the `TypeError` `'<type>' object cannot be interpreted as an integer`;
otherwise `nb_index` runs: its exception propagates; a result that is not an `int` is the
`TypeError` `<T>.__index__() must return an int, not <U>`; an exact `int` is returned; a strict
subclass raises the `DeprecationWarning`, which is an exception under an `"error"` filter, and is
otherwise returned as it is. `PyNumber_Index` (`:1455-1463`) replaces a result that is not an
exact `int` with an exact `int` of the same value. -/
def IndexExact : Prop :=
  ∀ (rt : Rt) (item : Val) (w : World),
    indexCheck w item =
      (hasGroup w (typeOf w item) .number && (slotOf w (typeOf w item) .nb_index).isSome) ∧
    (∀ i, intOf w item = some i → numberIndex rt item w = .ok item w) ∧
    (intOf w item = none → slotIn w item .nb_index = none →
      numberIndex rt item w = .err (.exc B.TypeError
        ("'" ++ trunc 200 (typeName w item) ++ "' object cannot be interpreted as an integer")
        none) w) ∧
    (∀ f, intOf w item = none → slotIn w item .nb_index = some f →
      numberIndex rt item w =
        match callUnaryNb rt .nb_index "__index__" f item w with
        | .err e w1 => .err e w1
        | .ok r w1 =>
          match intOf w1 r with
          | none => .err (.exc B.TypeError (objFQN w1 item ++ ".__index__() must return an int, not "
              ++ objFQN w1 r) none) w1
          | some _ =>
            if typeOf w1 r = B.int then .ok r w1
            else if w1.warnError then
              .err (.exc B.DeprecationWarning (strictSubclassMsg w1 item r "__index__" "int")
                none) w1
            else .ok r w1) ∧
    pyNumberIndexObj rt item w =
      match numberIndex rt item w with
      | .err e w1 => .err e w1
      | .ok r w1 => .ok (if typeOf w1 r = B.int then r else .int ((intOf w1 r).getD 0)) w1

theorem indexExact_proven : IndexExact := by
  intro rt item w
  refine ⟨rfl, fun i h => ?_, fun h1 h2 => ?_, fun f h1 h2 => ?_, ?_⟩
  · simp [numberIndex, h]
  · have hc : indexCheck w item = false := by simp [indexCheck_eq_slotIn, h2]
    simp [numberIndex, h1, hc, typeErr, raiseC]
  · have hc : indexCheck w item = true := by simp [indexCheck_eq_slotIn, h2]
    have hs : slotOf w (typeOf w item) .nb_index = some f := by
      unfold slotIn at h2
      cases hg : hasGroup w (typeOf w item) .number <;> simp_all
    simp only [numberIndex, M.bind_app, getW_app, h1, hc, Bool.not_true, Bool.false_eq_true,
      ite_false, hs]
    cases callUnaryNb rt .nb_index "__index__" f item w with
    | err e w1 => rfl
    | ok r w1 =>
      simp only [getW_app]
      cases intOf w1 r with
      | none => simp [typeErr, raiseC]
      | some j =>
        by_cases ht : typeOf w1 r = B.int
        · simp [ht]
        · cases hw : w1.warnError <;> simp [ht, hw, warnC]
  · simp only [pyNumberIndexObj, M.bind_app, getW_app]
    cases numberIndex rt item w with
    | err e w1 => rfl
    | ok r w1 => by_cases ht : typeOf w1 r = B.int <;> simp [ht]

/-! ## The buffer protocol as `PyNumber_Long` and `PyFloat_FromString` use it -/

/-- **`PyObject_GetBuffer(o, &view, PyBUF_SIMPLE)`, every branch** (`Objects/abstract.c:438-458`,
with `slot_bf_getbuffer`, `Objects/typeobject.c:11418-11461`). No `bf_getbuffer` is the
`TypeError` `a bytes-like object is required, not '<type>'` (`%.100s`). A class's `__buffer__`
is called as `__buffer__(o, 0)` (`PyBUF_SIMPLE`): its exception propagates; a result that is
not exactly a `memoryview` is the `TypeError` `<T>.__buffer__() must return a memoryview, not <U>`
with the names read after the call; a memoryview gives its bytes and is kept as `view.obj`'s
wrapper. A C exporter (`bytes`, `bytearray`, `memoryview`) gives its bytes with no call. -/
def GetBufferExact : Prop :=
  ∀ (rt : Rt) (o : Val) (w : World),
    (slotIn w o .bf_getbuffer = none →
      pyObjectGetBuffer rt o w = .err (.exc B.TypeError
        ("a bytes-like object is required, not '" ++ trunc 100 (typeName w o) ++ "'") none) w) ∧
    (∀ e w1, slotIn w o .bf_getbuffer = some .generic →
      vectorcallMethod rt "__buffer__" [o, .int 0] w = .err e w1 →
      pyObjectGetBuffer rt o w = .err e w1) ∧
    (∀ ret w1, slotIn w o .bf_getbuffer = some .generic →
      vectorcallMethod rt "__buffer__" [o, .int 0] w = .ok ret w1 →
      typeOf w1 ret ≠ B.memoryview →
      pyObjectGetBuffer rt o w = .err (.exc B.TypeError (objFQN w1 o ++
        ".__buffer__() must return a memoryview, not " ++ objFQN w1 ret) none) w1) ∧
    (∀ ret w1 bs, slotIn w o .bf_getbuffer = some .generic →
      vectorcallMethod rt "__buffer__" [o, .int 0] w = .ok ret w1 →
      typeOf w1 ret = B.memoryview → payloadOf w1 ret = some (.bytes bs) →
      pyObjectGetBuffer rt o w = .ok ⟨bs, some ret⟩ w1) ∧
    (∀ f bs, slotIn w o .bf_getbuffer = some f → f ≠ .generic →
      payloadOf w o = some (.bytes bs) → pyObjectGetBuffer rt o w = .ok ⟨bs, none⟩ w)

theorem getBufferExact_proven : GetBufferExact := by
  intro rt o w
  refine ⟨fun h => ?_, fun e w1 h hc => ?_, fun ret w1 h hc ht => ?_,
    fun ret w1 bs h hc ht hp => ?_, fun f bs h hf hp => ?_⟩
  · simp [pyObjectGetBuffer, h, typeErr, raiseC]
  · simp [pyObjectGetBuffer, h, slotBfGetbuffer, hc]
  · simp [pyObjectGetBuffer, h, slotBfGetbuffer, hc, ht, typeErr, raiseC]
  · simp [pyObjectGetBuffer, h, slotBfGetbuffer, hc, ht, hp]
  · cases f with
    | generic => exact absurd rfl hf
    | _ => simp [pyObjectGetBuffer, h, hp]

/-- **`PyBuffer_Release`, every branch** (`Objects/abstract.c:816-829`, with
`bufferwrapper_releasebuf` and `releasebuffer_call_python`, `Objects/typeobject.c:11374-11399`,
`:11515-11572`). A C exporter's release changes nothing visible. For the wrapper of a class's
`__buffer__`, `__release_buffer__(o, mv)` runs with the memoryview `__buffer__` returned exactly
when `o`'s type has `slot_bf_releasebuffer` at release time; an exception it raises is reported as
unraisable and dropped, so the release itself never raises a Python exception. -/
def BufferReleaseExact : Prop :=
  ∀ (rt : Rt) (o : Val) (bs : List Nat) (w : World),
    pyBufferRelease rt o ⟨bs, none⟩ w = .ok () w ∧
    (∀ mv, slotIn w o .bf_releasebuffer ≠ some .generic →
      pyBufferRelease rt o ⟨bs, some mv⟩ w = .ok () w) ∧
    (∀ mv, slotIn w o .bf_releasebuffer = some .generic →
      pyBufferRelease rt o ⟨bs, some mv⟩ w =
        match vectorcallMethod rt "__release_buffer__" [o, mv] w with
        | .ok _ w1 => .ok () w1
        | .err (.exc _ _ _) w1 => .ok () w1
        | .err e w1 => .err e w1)

theorem bufferReleaseExact_proven : BufferReleaseExact := by
  intro rt o bs w
  refine ⟨?_, fun mv h => ?_, fun mv h => ?_⟩
  · simp [pyBufferRelease]
  · simp [pyBufferRelease, h]
  · simp only [pyBufferRelease, getW_app, M.bind_app, h, beq_self_eq_true, ite_true, tryM_app]
    cases vectorcallMethod rt "__release_buffer__" [o, mv] w with
    | ok a w1 => rfl
    | err e w1 => cases e <;> rfl

/-- The outcome of a run, without its world. -/
def R.out {α : Type} : R α → Except PyErr α
  | .ok a _ => .ok a
  | .err e _ => .error e

/-- A model stop (fuel or a gap), never a Python outcome. -/
def PyErr.isStop : PyErr → Bool
  | .exc _ _ _ => false
  | _ => true

/-- The release ends normally or stops the model; it never raises a Python exception. -/
theorem bufferRelease_ok_or_stop (rt : Rt) (o : Val) (b : PyBuf) (w : World) :
    (∃ w2, pyBufferRelease rt o b w = .ok () w2) ∨
      (∃ e w2, pyBufferRelease rt o b w = .err e w2 ∧ e.isStop = true) := by
  have hrel := bufferReleaseExact_proven rt o b.data w
  rcases b with ⟨bs, _ | mv⟩
  · exact Or.inl ⟨w, hrel.1⟩
  · by_cases hs : slotIn w o .bf_releasebuffer = some .generic
    · rw [hrel.2.2 mv hs]
      cases vectorcallMethod rt "__release_buffer__" [o, mv] w with
      | ok _ w1 => exact Or.inl ⟨w1, rfl⟩
      | err e w1 =>
        cases e with
        | exc _ _ _ => exact Or.inl ⟨w1, rfl⟩
        | fuel => exact Or.inr ⟨_, w1, rfl, rfl⟩
        | gap _ => exact Or.inr ⟨_, w1, rfl, rfl⟩
    · exact Or.inl ⟨w, hrel.2.1 mv hs⟩

/-- `withRelease body rel` has the outcome of `body`, unless `rel` stops the model. -/
theorem withRelease_twin {α : Type} (body : M α) (rel : M Unit) (w : World)
    (hrel : ∀ w1, (∃ w2, rel w1 = .ok () w2) ∨ (∃ e w2, rel w1 = .err e w2 ∧ e.isStop = true)) :
    (withRelease body rel w).out = (body w).out ∨
      ∃ e w2, withRelease body rel w = .err e w2 ∧ e.isStop = true := by
  unfold withRelease
  cases body w with
  | ok a w1 =>
    rcases hrel w1 with ⟨w2, h⟩ | ⟨e, w2, h, hs⟩
    · left; simp [h, R.out]
    · right; exact ⟨e, w2, by simp [h], hs⟩
  | err e w1 =>
    cases e with
    | exc c m v =>
      rcases hrel w1 with ⟨w2, h⟩ | ⟨e', w2, h, hs⟩
      · left; simp [h, R.out]
      · right; exact ⟨e', w2, by simp [h], hs⟩
    | fuel => left; rfl
    | gap _ => left; rfl

/-! ## `PyNumber_Long` -/

/-- **`PyNumber_Long`, every branch, in source order** (`Objects/abstract.c:1518-1599`). An exact
`int` is returned as it is. With `nb_int`: its exception propagates; a result that is not an
`int` is the `TypeError` `<T>.__int__() must return an int, not <U>`; an exact `int` is returned;
a strict subclass (a `bool` too) raises the `DeprecationWarning` (an exception under an `"error"`
filter) and is otherwise copied to an exact `int`. Without `nb_int` but with `nb_index`,
`PyNumber_Index`. Then a `str` (or subclass) goes to `PyLong_FromUnicodeObject(o, 10)`; a `bytes`,
then a `bytearray` (or subclass), to `_PyLong_FromBytes`; then `PyObject_GetBuffer`: on success
`_PyLong_FromBytes` of the bytes, then the release (whatever the parse did); on a Python
exception from the attempt, that exception is dropped and the result is the `TypeError`
`int() argument must be a string, a bytes-like object or a real number, not '<type>'`, the name
read in the world the attempt left. -/
def LongExact : Prop :=
  ∀ (rt : Rt) (o : Val) (w : World),
    (typeOf w o = B.int → pyNumberLong rt o w = .ok o w) ∧
    (∀ f, typeOf w o ≠ B.int → slotIn w o .nb_int = some f →
      pyNumberLong rt o w =
        match callUnaryNb rt .nb_int "__int__" f o w with
        | .err e w1 => .err e w1
        | .ok r w1 =>
          match intOf w1 r with
          | none => .err (.exc B.TypeError (objFQN w1 o ++ ".__int__() must return an int, not "
              ++ objFQN w1 r) none) w1
          | some i =>
            if typeOf w1 r = B.int then .ok r w1
            else if w1.warnError then
              .err (.exc B.DeprecationWarning (strictSubclassMsg w1 o r "__int__" "int") none) w1
            else .ok (.int i) w1) ∧
    (∀ f, typeOf w o ≠ B.int → slotIn w o .nb_int = none → slotIn w o .nb_index = some f →
      pyNumberLong rt o w = pyNumberIndexObj rt o w) ∧
    (∀ s, typeOf w o ≠ B.int → slotIn w o .nb_int = none → slotIn w o .nb_index = none →
      strOf w o = some s → pyNumberLong rt o w = longFromUnicode10 rt o s w) ∧
    (∀ bs, typeOf w o ≠ B.int → slotIn w o .nb_int = none → slotIn w o .nb_index = none →
      strOf w o = none → isSubtype w (typeOf w o) B.bytes = true →
      payloadOf w o = some (.bytes bs) → pyNumberLong rt o w = longFromBytes10 bs w) ∧
    (∀ bs, typeOf w o ≠ B.int → slotIn w o .nb_int = none → slotIn w o .nb_index = none →
      strOf w o = none → isSubtype w (typeOf w o) B.bytes = false →
      isSubtype w (typeOf w o) B.bytearray = true →
      payloadOf w o = some (.bytes bs) → pyNumberLong rt o w = longFromBytes10 bs w) ∧
    (typeOf w o ≠ B.int → slotIn w o .nb_int = none → slotIn w o .nb_index = none →
      strOf w o = none → isSubtype w (typeOf w o) B.bytes = false →
      isSubtype w (typeOf w o) B.bytearray = false →
      pyNumberLong rt o w =
        match pyObjectGetBuffer rt o w with
        | .ok b w1 => withRelease (longFromBytes10 b.data) (pyBufferRelease rt o b) w1
        | .err (.exc _ _ _) w1 => .err (.exc B.TypeError
            ("int() argument must be a string, a bytes-like object or a real number, not '" ++
              trunc 200 (typeName w1 o) ++ "'") none) w1
        | .err e w1 => .err e w1)

theorem longExact_proven : LongExact := by
  intro rt o w
  refine ⟨fun h => ?_, fun f h0 h1 => ?_, fun f h0 h1 h2 => ?_, fun s h0 h1 h2 h3 => ?_,
    fun bs h0 h1 h2 h3 h4 h5 => ?_, fun bs h0 h1 h2 h3 h4 h5 h6 => ?_,
    fun h0 h1 h2 h3 h4 h5 => ?_⟩
  · simp [pyNumberLong, h]
  · simp only [pyNumberLong, M.bind_app, getW_app, h0, beq_iff_eq, ite_false, h1]
    cases callUnaryNb rt .nb_int "__int__" f o w with
    | err e w1 => rfl
    | ok r w1 =>
      simp only [getW_app]
      cases intOf w1 r with
      | none => simp [typeErr, raiseC]
      | some j =>
        by_cases ht : typeOf w1 r = B.int
        · simp [ht]
        · cases hw : w1.warnError <;> simp [ht, hw, warnC]
  · simp [pyNumberLong, h0, h1, h2]
  · simp [pyNumberLong, h0, h1, h2, h3]
  · simp [pyNumberLong, h0, h1, h2, h3, h4, h5]
  · simp [pyNumberLong, h0, h1, h2, h3, h4, h5, h6]
  · simp only [pyNumberLong, M.bind_app, getW_app, h0, beq_iff_eq, ite_false, h1, h2, h3, h4, h5,
      Bool.false_eq_true, tryGetBuffer, tryM_app, M.bind_app]
    cases pyObjectGetBuffer rt o w with
    | ok b w1 => rfl
    | err e w1 => cases e <;> simp [typeErr, raiseC]

/-- **`int()` of an object with a class `__buffer__` is `int()` of the bytes it exposes, and a
failing `__buffer__` never escapes** (`Objects/abstract.c:1581-1598`; the documentation of `int()`
accepts any bytes-like object as a literal). For `o` with no `nb_int`/`nb_index`, not a `str`,
`bytes` or `bytearray`, whose `bf_getbuffer` is `slot_bf_getbuffer`, and every `rt` (so
`__buffer__`, `__release_buffer__` and the rest are arbitrary code): `__buffer__` raising, or
returning anything but a `memoryview`, gives exactly the `int()` `TypeError`, naming the type as
it is after the call; `__buffer__` returning a memoryview over `bs` gives the outcome of
`_PyLong_FromBytes(bs)`, the parser of the `bytes` branch (`LongExact`), value or `ValueError`
alike, unless the release step stops the model (fuel or a gap, never a Python outcome): an
exception from `__release_buffer__` does not change it. -/
def IntBufferTwin : Prop :=
  ∀ (rt : Rt) (o : Val) (w : World),
    typeOf w o ≠ B.int → slotIn w o .nb_int = none → slotIn w o .nb_index = none →
    strOf w o = none → isSubtype w (typeOf w o) B.bytes = false →
    isSubtype w (typeOf w o) B.bytearray = false → slotIn w o .bf_getbuffer = some .generic →
    (∀ cls m v w1, vectorcallMethod rt "__buffer__" [o, .int 0] w = .err (.exc cls m v) w1 →
      pyNumberLong rt o w = .err (.exc B.TypeError
        ("int() argument must be a string, a bytes-like object or a real number, not '" ++
          trunc 200 (typeName w1 o) ++ "'") none) w1) ∧
    (∀ ret w1, vectorcallMethod rt "__buffer__" [o, .int 0] w = .ok ret w1 →
      typeOf w1 ret ≠ B.memoryview →
      pyNumberLong rt o w = .err (.exc B.TypeError
        ("int() argument must be a string, a bytes-like object or a real number, not '" ++
          trunc 200 (typeName w1 o) ++ "'") none) w1) ∧
    (∀ ret w1 bs, vectorcallMethod rt "__buffer__" [o, .int 0] w = .ok ret w1 →
      typeOf w1 ret = B.memoryview → payloadOf w1 ret = some (.bytes bs) →
      (pyNumberLong rt o w).out = (longFromBytes10 bs w1).out ∨
        ∃ e w2, pyNumberLong rt o w = .err e w2 ∧ e.isStop = true)

theorem intBufferTwin_proven : IntBufferTwin := by
  intro rt o w h0 h1 h2 h3 h4 h5 hg
  have hl := (longExact_proven rt o w).2.2.2.2.2.2 h0 h1 h2 h3 h4 h5
  have gb := getBufferExact_proven rt o w
  refine ⟨fun cls m v w1 hc => ?_, fun ret w1 hc ht => ?_, fun ret w1 bs hc ht hp => ?_⟩
  · rw [hl, gb.2.1 _ _ hg hc]
  · rw [hl, gb.2.2.1 _ _ hg hc ht]
  · rw [hl, gb.2.2.2.1 _ _ _ hg hc ht hp]
    exact withRelease_twin _ _ _ (bufferRelease_ok_or_stop rt o _)

/-! ## `PyNumber_Float` -/

/-- **`PyNumber_Float`, every branch, in source order** (`Objects/abstract.c:1601-1658`). An exact
`float` is returned as it is. With `nb_float`: its exception propagates; an exact `float` result
is returned; any other result that is not a `float` is the `TypeError`
`<T>.__float__() must return a float, not <U>`; a strict subclass raises the
`DeprecationWarning` (an exception under an `"error"` filter) and is otherwise copied to a new
exact `float`. Without `nb_float` but with `nb_index`: `_PyNumber_Index` (its error
propagating), then `PyLong_AsDouble` of the value (`OverflowError` past the double range), as a
new `float`. A `float` subclass with no `nb_float` is copied; anything else goes to
`PyFloat_FromString`. -/
def FloatExact : Prop :=
  ∀ (rt : Rt) (o : Val) (w : World),
    (typeOf w o = B.float → pyNumberFloat rt o w = .ok o w) ∧
    (∀ f, typeOf w o ≠ B.float → slotIn w o .nb_float = some f →
      pyNumberFloat rt o w =
        match callUnaryNb rt .nb_float "__float__" f o w with
        | .err e w1 => .err e w1
        | .ok r w1 =>
          if typeOf w1 r = B.float then .ok r w1
          else match floatOf w1 r with
            | none => .err (.exc B.TypeError (objFQN w1 o ++
                ".__float__() must return a float, not " ++ objFQN w1 r) none) w1
            | some x =>
              if w1.warnError then
                .err (.exc B.DeprecationWarning (strictSubclassMsg w1 o r "__float__" "float")
                  none) w1
              else mkFloat x w1) ∧
    (∀ f, typeOf w o ≠ B.float → slotIn w o .nb_float = none → slotIn w o .nb_index = some f →
      pyNumberFloat rt o w =
        match numberIndex rt o w with
        | .err e w1 => .err e w1
        | .ok r w1 =>
          match (pyToM (Binary64.PyLong_AsDouble ((intOf w1 r).getD 0)) : M Binary64.F64) w1 with
          | .ok x w2 => mkFloat x w2
          | .err e w2 => .err e w2) ∧
    (typeOf w o ≠ B.float → slotIn w o .nb_float = none → slotIn w o .nb_index = none →
      pyNumberFloat rt o w =
        match floatOf w o with
        | some x => mkFloat x w
        | none => floatFromString rt o w)

theorem floatExact_proven : FloatExact := by
  intro rt o w
  refine ⟨fun h => ?_, fun f h0 h1 => ?_, fun f h0 h1 h2 => ?_, fun h0 h1 h2 => ?_⟩
  · simp [pyNumberFloat, h]
  · simp only [pyNumberFloat, M.bind_app, getW_app, h0, beq_iff_eq, ite_false, h1]
    cases callUnaryNb rt .nb_float "__float__" f o w with
    | err e w1 => rfl
    | ok r w1 =>
      simp only [getW_app]
      by_cases ht : typeOf w1 r = B.float
      · simp [ht]
      · cases floatOf w1 r with
        | none => simp [ht, typeErr, raiseC]
        | some x => cases hw : w1.warnError <;> simp [ht, hw, warnC]
  · simp only [pyNumberFloat, M.bind_app, getW_app, h0, beq_iff_eq, ite_false, h1, h2]
    cases numberIndex rt o w with
    | err e w1 => rfl
    | ok r w1 =>
      simp only [getW_app]
      cases (pyToM (Binary64.PyLong_AsDouble ((intOf w1 r).getD 0)) : M Binary64.F64) w1 <;> rfl
  · simp only [pyNumberFloat, M.bind_app, getW_app, h0, beq_iff_eq, ite_false, h1, h2]
    cases floatOf w o <;> rfl

/-- **`PyFloat_FromString`, every branch, in source order** (`Objects/floatobject.c:179-227`), the
last step of `PyNumber_Float`. A `str` (or subclass) is converted after the decimal and space
transformation; a `bytes`, then a `bytearray` (or subclass), by its bytes; otherwise
`PyObject_GetBuffer`: on success its bytes, converted before the buffer is released (so the
`ValueError`'s `repr(v)` runs first); on a Python exception from the attempt, that exception is
dropped and the result is the `TypeError` `float() argument must be a string or a real number,
not '<type>'`, the name read in the world the attempt left. The conversion (`floatParse`) is
`Binary64.PyFloat_FromString` of the text, its `ValueError` carrying `repr(v)`. -/
def FromStringExact : Prop :=
  ∀ (rt : Rt) (o : Val) (w : World),
    (∀ s, strOf w o = some s →
      floatFromString rt o w = floatParse rt o (.str (s.toList.map (·.toNat))) w) ∧
    (∀ bs, strOf w o = none → isSubtype w (typeOf w o) B.bytes = true →
      payloadOf w o = some (.bytes bs) → floatFromString rt o w = floatParse rt o (.bytes bs) w) ∧
    (∀ bs, strOf w o = none → isSubtype w (typeOf w o) B.bytes = false →
      isSubtype w (typeOf w o) B.bytearray = true →
      payloadOf w o = some (.bytes bs) → floatFromString rt o w = floatParse rt o (.bytes bs) w) ∧
    (strOf w o = none → isSubtype w (typeOf w o) B.bytes = false →
      isSubtype w (typeOf w o) B.bytearray = false →
      floatFromString rt o w =
        match pyObjectGetBuffer rt o w with
        | .ok b w1 => withRelease (floatParse rt o (.bytes b.data)) (pyBufferRelease rt o b) w1
        | .err (.exc _ _ _) w1 => .err (.exc B.TypeError
            ("float() argument must be a string or a real number, not '" ++
              trunc 200 (typeName w1 o) ++ "'") none) w1
        | .err e w1 => .err e w1)

theorem fromStringExact_proven : FromStringExact := by
  intro rt o w
  refine ⟨fun s h => ?_, fun bs h0 h1 h2 => ?_, fun bs h0 h1 h2 h3 => ?_, fun h0 h1 h2 => ?_⟩
  · simp [floatFromString, h]
  · simp [floatFromString, h0, h1, h2]
  · simp [floatFromString, h0, h1, h2, h3]
  · simp only [floatFromString, M.bind_app, getW_app, h0, h1, h2, Bool.false_eq_true, ite_false,
      tryGetBuffer, tryM_app, M.bind_app]
    cases pyObjectGetBuffer rt o w with
    | ok b w1 => rfl
    | err e w1 => cases e <;> simp [typeErr, raiseC]

/-- **The conversion of `PyFloat_FromString`** (`Objects/floatobject.c:139-177`, `:222-223`): a text
`Binary64.PyFloat_FromString` accepts gives a new `float` of that value; one it refuses with a
`ValueError` gives `could not convert string to float: <repr(v)>`, with `repr(v)` of the object
itself computed then (its exception propagating instead). -/
def FloatParseExact : Prop :=
  ∀ (rt : Rt) (o : Val) (a : Binary64.StrArg) (w : World),
    (∀ x, Binary64.PyFloat_FromString a = .ok x → floatParse rt o a w = mkFloat x w) ∧
    (∀ m, Binary64.PyFloat_FromString a = .error (.valueError m) →
      floatParse rt o a w =
        match rt.repr o w with
        | .ok r w1 => .err (.exc B.ValueError ("could not convert string to float: " ++ r) none) w1
        | .err e w1 => .err e w1)

theorem floatParseExact_proven : FloatParseExact := by
  intro rt o a w
  refine ⟨fun x h => ?_, fun m h => ?_⟩
  · simp [floatParse, h]
  · simp only [floatParse, h, M.bind_app]
    cases rt.repr o w <;> simp [valueErr, raiseC]

/-- **`float()` of an object with a class `__buffer__` converts the bytes it exposes, and a failing
`__buffer__` never escapes** (`Objects/abstract.c:1657`, `Objects/floatobject.c:205-227`; the
documentation of `float()` accepts a bytes-like object). For `o` with no `nb_float`/`nb_index`,
not a `float`, `str`, `bytes` or `bytearray`, whose `bf_getbuffer` is `slot_bf_getbuffer`, and
every `rt`: `__buffer__` raising, or returning anything but a `memoryview`, gives exactly the
`float()` `TypeError`, naming the type as it is after the call; a memoryview over `bs` gives the
outcome of `floatParse` of `bs` in the world `__buffer__` left (the value
`Binary64.PyFloat_FromString (.bytes bs)`, the same conversion `bytes` gets, or the `ValueError`
with `repr(o)` computed before the release), unless the release step stops the model. -/
def FloatBufferTwin : Prop :=
  ∀ (rt : Rt) (o : Val) (w : World),
    typeOf w o ≠ B.float → slotIn w o .nb_float = none → slotIn w o .nb_index = none →
    floatOf w o = none → strOf w o = none → isSubtype w (typeOf w o) B.bytes = false →
    isSubtype w (typeOf w o) B.bytearray = false → slotIn w o .bf_getbuffer = some .generic →
    (∀ cls m v w1, vectorcallMethod rt "__buffer__" [o, .int 0] w = .err (.exc cls m v) w1 →
      pyNumberFloat rt o w = .err (.exc B.TypeError
        ("float() argument must be a string or a real number, not '" ++
          trunc 200 (typeName w1 o) ++ "'") none) w1) ∧
    (∀ ret w1, vectorcallMethod rt "__buffer__" [o, .int 0] w = .ok ret w1 →
      typeOf w1 ret ≠ B.memoryview →
      pyNumberFloat rt o w = .err (.exc B.TypeError
        ("float() argument must be a string or a real number, not '" ++
          trunc 200 (typeName w1 o) ++ "'") none) w1) ∧
    (∀ ret w1 bs, vectorcallMethod rt "__buffer__" [o, .int 0] w = .ok ret w1 →
      typeOf w1 ret = B.memoryview → payloadOf w1 ret = some (.bytes bs) →
      (pyNumberFloat rt o w).out = (floatParse rt o (.bytes bs) w1).out ∨
        ∃ e w2, pyNumberFloat rt o w = .err e w2 ∧ e.isStop = true)

theorem floatBufferTwin_proven : FloatBufferTwin := by
  intro rt o w h0 h1 h2 h3 h4 h5 h6 hg
  have hf : pyNumberFloat rt o w = floatFromString rt o w := by
    rw [(floatExact_proven rt o w).2.2.2 h0 h1 h2, h3]
  have hl := (fromStringExact_proven rt o w).2.2.2 h4 h5 h6
  have gb := getBufferExact_proven rt o w
  refine ⟨fun cls m v w1 hc => ?_, fun ret w1 hc ht => ?_, fun ret w1 bs hc ht hp => ?_⟩
  · rw [hf, hl, gb.2.1 _ _ hg hc]
  · rw [hf, hl, gb.2.2.1 _ _ hg hc ht]
  · rw [hf, hl, gb.2.2.2.1 _ _ _ hg hc ht hp]
    exact withRelease_twin _ _ _ (bufferRelease_ok_or_stop rt o _)

/-! ## `PyNumber_ToBase` -/

/-- **`PyNumber_ToBase`, every branch** (`Objects/abstract.c:1661-1675`): a base other than 2, 8,
10 and 16 is the `SystemError` `PyNumber_ToBase: base must be 2, 8, 10 or 16` before `n` is
looked at; otherwise `_PyNumber_Index(n)` (its error propagating) and `_PyLong_Format` of its
value: base 10 is the decimal text (the 4300-digit `ValueError` above that), bases 2, 8, 16 are
the sign, then `0b`/`0o`/`0x`, then the lower-case digits of the magnitude. -/
def ToBaseExact : Prop :=
  ∀ (rt : Rt) (n : Val) (base : Int) (w : World),
    (base ≠ 2 → base ≠ 8 → base ≠ 10 → base ≠ 16 →
      pyNumberToBase rt n base w =
        .err (.exc B.SystemError "PyNumber_ToBase: base must be 2, 8, 10 or 16" none) w) ∧
    ((base = 2 ∨ base = 8 ∨ base = 10 ∨ base = 16) →
      pyNumberToBase rt n base w =
        match numberIndex rt n w with
        | .err e w1 => .err e w1
        | .ok r w1 =>
          let i := (intOf w1 r).getD 0
          if base = 10 then
            (if intStrTooLong i then .err (.exc B.ValueError intStrLimitMsg none) w1
             else .ok (.str (toString i)) w1)
          else .ok (.str ((if i < 0 then "-" else "") ++
            (if base = 2 then "0b" else if base = 8 then "0o" else "0x") ++
            String.ofList (Nat.toDigits base.toNat i.natAbs))) w1)

theorem toBaseExact_proven : ToBaseExact := by
  intro rt n base w
  refine ⟨fun h2 h8 h10 h16 => ?_, fun h => ?_⟩
  · simp [pyNumberToBase, h2, h8, h10, h16, systemErr, raiseC]
  · have hb : (base == 2 || base == 8 || base == 10 || base == 16) = true := by
      rcases h with h | h | h | h <;> simp [h]
    simp only [pyNumberToBase, hb, Bool.not_true, Bool.false_eq_true, ite_false, M.bind_app,
      getW_app]
    cases numberIndex rt n w with
    | err e w1 => rfl
    | ok r w1 =>
      simp only
      rcases h with h | h | h | h <;> subst h
      · simp [longFormat]
      · simp [longFormat]
      · by_cases hl : intStrTooLong ((intOf w1 r).getD 0) = true <;>
          simp [longFormat, intDecimalString, hl, valueErr, raiseC]
      · simp [longFormat]

/-! ## `PyNumber_Check` -/

/-- **`PyNumber_Check`** (`Objects/abstract.c:912-919`): true exactly when the type has a non-NULL
`tp_as_number` and either `nb_index`, `nb_int` or `nb_float`, or the object passes
`PyComplex_Check` (`complex` or a subclass, `Include/complexobject.h:13`). In particular every
instance of `complex` or a subclass, which has a `tp_as_number`, passes, whatever its slots, and
the `complex` type object itself does not (its type is `type`). -/
def NumberCheckExact : Prop :=
  ∀ (o : Val) (w : World),
    pyNumberCheck w o = (hasGroup w (typeOf w o) .number &&
      ((slotOf w (typeOf w o) .nb_index).isSome || (slotOf w (typeOf w o) .nb_int).isSome ||
        (slotOf w (typeOf w o) .nb_float).isSome || isSubtype w (typeOf w o) B.complex)) ∧
    (hasGroup w (typeOf w o) .number = true → isSubtype w (typeOf w o) B.complex = true →
      pyNumberCheck w o = true)

theorem numberCheckExact_proven : NumberCheckExact := by
  intro o w
  refine ⟨rfl, fun h hc => ?_⟩
  simp [pyNumberCheck, h, hc]

/-! ## `ternary_op`, `PyNumber_Power`, `_PyNumber_PowerNoMod` -/

/-- The slot functions `ternary_op` tries before the third operand's, in order, and its `slotw`
after them (`Objects/abstract.c:1037-1082`): `slotw` is dropped when both operands have the
same type or the same slot function; with both, a right operand whose type is a subtype of the
left one's goes first, and then `slotw` is cleared. -/
def ternCands (w : World) (v u : Val) : List SlotFn × Option SlotFn :=
  let sv := slotIn w v .nb_power
  let sw := if typeOf w u ≠ typeOf w v then
      (if slotIn w u .nb_power = sv then none else slotIn w u .nb_power)
    else none
  match sv, sw with
  | some a, some b =>
    if isSubtype w (typeOf w u) (typeOf w v) then ([b, a], none) else ([a, b], some b)
  | some a, none => ([a], none)
  | none, some b => ([b], some b)
  | none, none => ([], none)

/-- Call each candidate as `slot(v, w, z)`; the first result that is not `NotImplemented` is the
answer, and an exception stops the search. -/
def firstPow (rt : Rt) (v u z : Val) : List SlotFn → M Val
  | [] => pure .notImpl
  | f :: fs => do
    match ← callNbPower rt f v u z with
    | .notImpl => firstPow rt v u z fs
    | x => pure x

/-- The `TypeError` of `ternary_op`, `Objects/abstract.c:1101-1119`: two type names when `z` is
`None`, three otherwise, each cut to 100 bytes. -/
def ternMsg (w : World) (v u z : Val) (name : String) : String :=
  if z.is .none then
    "unsupported operand type(s) for " ++ trunc 100 name ++ ": '" ++ trunc 100 (typeName w v) ++
      "' and '" ++ trunc 100 (typeName w u) ++ "'"
  else
    "unsupported operand type(s) for " ++ trunc 100 name ++ ": '" ++ trunc 100 (typeName w v) ++
      "', '" ++ trunc 100 (typeName w u) ++ "', '" ++ trunc 100 (typeName w z) ++ "'"

/-- **`ternary_op`, `PyNumber_Power` and `_PyNumber_PowerNoMod`, every branch.** The candidate
slots of `v` and `w` in `ternCands` order, each called as `slot(v, w, z)`, the first answer
other than `NotImplemented` or the first exception ending the search; then the third operand's
`nb_power`, read in the world the calls left and skipped when it equals `slotv` or the `slotw`
left after the first stage (which is cleared when the subtype went first); then the
`TypeError` with the type names read last. `PyNumber_Power` is `ternary_op` with the name
`** or pow()`, and `_PyNumber_PowerNoMod` passes `z = None`. `Objects/abstract.c:1030-1121`,
`:1199-1209`. -/
def TernaryOpExact : Prop :=
  ∀ (rt : Rt) (v u z : Val) (name : String) (w : World),
    ternaryOp rt v u z name w =
      (match firstPow rt v u z (ternCands w v u).1 w with
      | .ok .notImpl w1 =>
        let sz0 := slotIn w1 z .nb_power
        let sz := if sz0 = slotIn w v .nb_power ∨ sz0 = (ternCands w v u).2 then none else sz0
        match (match sz with
          | some f => callNbPower rt f v u z w1
          | none => .ok .notImpl w1) with
        | .ok .notImpl w2 => .err (.exc B.TypeError (ternMsg w2 v u z name) none) w2
        | .ok x w2 => .ok x w2
        | .err e w2 => .err e w2
      | .ok x w1 => .ok x w1
      | .err e w1 => .err e w1) ∧
    pyNumberPower rt v u z w = ternaryOp rt v u z "** or pow()" w ∧
    pyNumberPowerNoMod rt v u w = ternaryOp rt v u .none "** or pow()" w

/-- The third stage of `ternary_op`, `Objects/abstract.c:1084-1119`, written out. -/
def ternZ (rt : Rt) (v u z : Val) (name : String) (sv sw : Option SlotFn) (w1 : World) : R Val :=
  let sz0 := slotIn w1 z .nb_power
  let sz := if sz0 = sv ∨ sz0 = sw then none else sz0
  match (match sz with
    | some f => callNbPower rt f v u z w1
    | none => .ok .notImpl w1) with
  | .ok .notImpl w2 => .err (.exc B.TypeError (ternMsg w2 v u z name) none) w2
  | .ok x w2 => .ok x w2
  | .err e w2 => .err e w2

theorem ternaryOpZ_eq (rt : Rt) (v u z : Val) (name : String) (sv sw : Option SlotFn)
    (w1 : World) : ternaryOpZ rt v u z name sv sw w1 = ternZ rt v u z name sv sw w1 := by
  unfold ternaryOpZ ternZ
  simp only [M.bind_app, getW_app]
  by_cases h : slotIn w1 z .nb_power = sv ∨ slotIn w1 z .nb_power = sw
  · have h' : (slotIn w1 z .nb_power == sv || slotIn w1 z .nb_power == sw) = true := by
      rcases h with h | h <;> simp [h]
    simp only [h', ite_true, h, M.pure_app]
    by_cases hz : z.is .none = true <;> simp [hz, ternMsg, typeErr, raiseC]
  · have h' : (slotIn w1 z .nb_power == sv || slotIn w1 z .nb_power == sw) = false := by
      simp only [not_or] at h
      simp [h.1, h.2]
    simp only [h', Bool.false_eq_true, ite_false, h]
    cases slotIn w1 z .nb_power with
    | none =>
      simp only [M.pure_app]
      by_cases hz : z.is .none = true <;> simp [hz, ternMsg, typeErr, raiseC]
    | some f =>
      simp only [M.bind_app]
      cases hc2 : callNbPower rt f v u z w1 with
      | err e w2 => simp
      | ok x w2 =>
        cases x <;> simp only [M.pure_app]
        by_cases hz : z.is .none = true <;> simp [hz, ternMsg, typeErr, raiseC]

theorem ternaryOpW_eq (rt : Rt) (v u z : Val) (name : String) (sv sw : Option SlotFn)
    (w : World) : ternaryOpW rt v u z name sv sw w =
      match sw with
      | some f =>
        match callNbPower rt f v u z w with
        | .ok .notImpl w1 => ternZ rt v u z name sv sw w1
        | .ok x w1 => .ok x w1
        | .err e w1 => .err e w1
      | none => ternZ rt v u z name sv sw w := by
  unfold ternaryOpW
  cases sw with
  | none => simp [ternaryOpZ_eq]
  | some f =>
    simp only [M.bind_app]
    cases callNbPower rt f v u z w with
    | err e w1 => rfl
    | ok x w1 => cases x <;> simp [ternaryOpZ_eq]

theorem firstPow_nil (rt : Rt) (v u z : Val) (w : World) :
    firstPow rt v u z [] w = .ok .notImpl w := rfl

theorem firstPow_cons (rt : Rt) (v u z : Val) (f : SlotFn) (fs : List SlotFn) (w : World) :
    firstPow rt v u z (f :: fs) w =
      match callNbPower rt f v u z w with
      | .ok .notImpl w1 => firstPow rt v u z fs w1
      | .ok x w1 => .ok x w1
      | .err e w1 => .err e w1 := by
  simp only [firstPow, M.bind_app]
  cases callNbPower rt f v u z w with
  | err e w1 => rfl
  | ok x w1 => cases x <;> rfl

theorem firstPow_one (rt : Rt) (v u z : Val) (a : SlotFn) (w : World) :
    firstPow rt v u z [a] w = callNbPower rt a v u z w := by
  rw [firstPow_cons]
  cases callNbPower rt a v u z w with
  | err e w1 => rfl
  | ok x w1 => cases x <;> rfl

theorem firstPow_two (rt : Rt) (v u z : Val) (a b : SlotFn) (w : World) :
    firstPow rt v u z [a, b] w =
      match callNbPower rt a v u z w with
      | .ok .notImpl w1 => callNbPower rt b v u z w1
      | .ok x w1 => .ok x w1
      | .err e w1 => .err e w1 := by
  rw [firstPow_cons]
  cases callNbPower rt a v u z w with
  | err e w1 => rfl
  | ok x w1 => cases x <;> first | rfl | exact firstPow_one rt v u z b w1

/-- Case on one slot call and close both sides by evaluation. -/
macro "close_pow " t:term : tactic =>
  `(tactic| (cases h : ($t) with
    | err e w1 => simp [h, M.bind_app, ternaryOpW_eq, firstPow_one, firstPow_two]
    | ok a w1 => (cases a <;> simp [h, M.bind_app, ternaryOpW_eq, firstPow_one, firstPow_two])))

theorem ternaryOpExact_proven : TernaryOpExact := by
  intro rt v u z name w
  refine ⟨?_, rfl, rfl⟩
  show _ = (match firstPow rt v u z (ternCands w v u).1 w with
      | .ok .notImpl w1 => ternZ rt v u z name (slotIn w v .nb_power) (ternCands w v u).2 w1
      | .ok x w1 => .ok x w1
      | .err e w1 => .err e w1)
  unfold ternaryOp ternCands
  simp only [M.bind_app, getW_app]
  rcases hv : slotIn w v .nb_power with _ | sv <;> rcases hu : slotIn w u .nb_power with _ | su <;>
    by_cases ht : typeOf w u = typeOf w v
  · simp [ht, ternaryOpW_eq, firstPow_nil]
  · simp [hu, ht, ternaryOpW_eq, firstPow_nil]
  · simp [ht, ternaryOpW_eq, firstPow_nil]
  · simp only [hu, ht, ne_eq, not_false_eq_true, bne_iff_ne, ite_true, decide_true,
      reduceCtorEq, beq_iff_eq, ite_false]
    close_pow callNbPower rt su v u z w
  · simp only [ht, bne_self_eq_false, Bool.false_eq_true, ite_false]
    close_pow callNbPower rt sv v u z w
  · simp only [hu, ht, ne_eq, not_false_eq_true, bne_iff_ne, ite_true, decide_true,
      reduceCtorEq, beq_iff_eq, ite_false]
    close_pow callNbPower rt sv v u z w
  · simp only [ht, bne_self_eq_false, Bool.false_eq_true, ite_false]
    close_pow callNbPower rt sv v u z w
  · by_cases hsame : su = sv
    · subst hsame
      simp only [hu, ht, ne_eq, not_false_eq_true, bne_iff_ne, ite_true, decide_true,
        beq_self_eq_true, ite_true]
      close_pow callNbPower rt su v u z w
    · have hne : (some su == some sv) = false := by simp [hsame]
      have hne' : ¬ (some su = some sv) := by simp [hsame]
      by_cases hsub : isSubtype w (typeOf w u) (typeOf w v) = true
      · simp only [hu, ht, ne_eq, not_false_eq_true, bne_iff_ne, ite_true, decide_true, hne,
          hne', Bool.false_eq_true, ite_false, hsub]
        cases h : callNbPower rt su v u z w with
        | err e w1 => simp [h, firstPow_two]
        | ok a w1 =>
          cases a
          case notImpl =>
            cases h2 : callNbPower rt sv v u z w1 with
            | err e2 w2 => simp [h, h2, firstPow_two]
            | ok b w2 => cases b <;> simp [h, h2, firstPow_two, ternaryOpW_eq]
          all_goals simp [h, firstPow_two]
      · simp only [hu, ht, ne_eq, not_false_eq_true, bne_iff_ne, ite_true, decide_true, hne,
          hne', Bool.false_eq_true, ite_false, hsub]
        cases h : callNbPower rt sv v u z w with
        | err e w1 => simp [h, firstPow_two]
        | ok a w1 =>
          cases a
          case notImpl =>
            cases h2 : callNbPower rt su v u z w1 with
            | err e2 w2 => simp [h, h2, firstPow_two, ternaryOpW_eq]
            | ok b w2 => cases b <;> simp [h, h2, firstPow_two, ternaryOpW_eq]
          all_goals simp [h, firstPow_two]

end PyLean.TypeObj
