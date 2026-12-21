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

/-! ## `PyNumber_Long` -/

/-- **`PyNumber_Long`, every branch, in source order** (`Objects/abstract.c:1518-1599`). An exact
`int` is returned as it is. With `nb_int`: its exception propagates; a result that is not an
`int` is the `TypeError` `<T>.__int__() must return an int, not <U>`; an exact `int` is returned;
a strict subclass (a `bool` too) raises the `DeprecationWarning` (an exception under an `"error"`
filter) and is otherwise copied to an exact `int`. Without `nb_int` but with `nb_index`,
`PyNumber_Index`. Then a `str` (or subclass) goes to `PyLong_FromUnicodeObject(o, 10)`, a
`bytes` or `bytearray` (the model's buffers) to `_PyLong_FromBytes`, and anything else is the
`TypeError` `int() argument must be a string, a bytes-like object or a real number, not '<type>'`.
-/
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
      strOf w o = none → payloadOf w o = some (.bytes bs) →
      pyNumberLong rt o w = longFromBytes10 bs w) ∧
    (typeOf w o ≠ B.int → slotIn w o .nb_int = none → slotIn w o .nb_index = none →
      strOf w o = none → (∀ bs, payloadOf w o ≠ some (.bytes bs)) →
      pyNumberLong rt o w = .err (.exc B.TypeError
        ("int() argument must be a string, a bytes-like object or a real number, not '" ++
          trunc 200 (typeName w o) ++ "'") none) w)

theorem longExact_proven : LongExact := by
  intro rt o w
  refine ⟨fun h => ?_, fun f h0 h1 => ?_, fun f h0 h1 h2 => ?_, fun s h0 h1 h2 h3 => ?_,
    fun bs h0 h1 h2 h3 h4 => ?_, fun h0 h1 h2 h3 h4 => ?_⟩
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
  · simp [pyNumberLong, h0, h1, h2, h3, h4]
  · have h5 : ∀ p, payloadOf w o = some p →
        (match p with | .bytes bs => longFromBytes10 bs | _ => (typeErr
          s!"int() argument must be a string, a bytes-like object or a real number, not '{trunc 200 (typeName w o)}'" : M Val)) w =
        .err (.exc B.TypeError
          ("int() argument must be a string, a bytes-like object or a real number, not '" ++
            trunc 200 (typeName w o) ++ "'") none) w := by
      intro p hp
      cases p <;> simp_all [typeErr, raiseC]
    simp only [pyNumberLong, M.bind_app, getW_app, h0, beq_iff_eq, ite_false, h1, h2, h3]
    cases hp : payloadOf w o with
    | none => simp [typeErr, raiseC]
    | some p =>
      have := h5 p hp
      cases p <;> simp_all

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
`tp_as_number` with `nb_index`, `nb_int` or `nb_float` (the model has no `complex`, so the
`PyComplex_Check` disjunct is false). -/
def NumberCheckExact : Prop :=
  ∀ (o : Val) (w : World),
    pyNumberCheck w o = (hasGroup w (typeOf w o) .number &&
      ((slotOf w (typeOf w o) .nb_index).isSome || (slotOf w (typeOf w o) .nb_int).isSome ||
        (slotOf w (typeOf w o) .nb_float).isSome))

theorem numberCheckExact_proven : NumberCheckExact := by
  intro o w
  unfold pyNumberCheck slotIn
  cases h : hasGroup w (typeOf w o) .number <;> simp [h, Slot.group]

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
