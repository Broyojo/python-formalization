import PyLean.TypeObj.PropsAbstractNum2

/-!
`object_issubclass` and the sequence functions of `Objects/abstract.c` that dispatch to slots:
`PySequence_Check`, `PySequence_Size`, `PySequence_Concat`, `PySequence_Repeat`,
`PySequence_InPlaceConcat`, `PySequence_InPlaceRepeat`, every branch.

Every theorem is over every `rt`: `__subclasscheck__`, `__bases__`, `__add__`, `__mul__`,
`__iadd__`, `__imul__`, `__len__` are arbitrary user code that may raise, re-enter and change the
world, and the type name in an error is read in the world the calls left.
-/

namespace PyLean.TypeObj

/-! ## `object_issubclass` -/

/-- **`object_issubclass`, every branch, in source order** (`Objects/abstract.c:2731-2788`). An
exact `type` second argument answers true for `derived is cls` with no call, and otherwise goes
to `recursive_issubclass`; a union is replaced by its `args` tuple; a tuple (or tuple subclass)
is "any", stopping at the first true answer or exception; otherwise `__subclasscheck__` looked up
on the type of `cls` decides through the truth of its result (a failed lookup or call
propagates), and with no checker `recursive_issubclass` decides. `fuel` stands for
`_Py_EnterRecursiveCallTstate`. -/
def IssubclassExact : Prop :=
  ∀ (rt : Rt) (fuel : Nat) (derived cls : Val) (w : World),
    (typeOf w cls = B.type → derived.is cls = true →
      objectIssubclass rt (fuel + 1) derived cls w = .ok true w) ∧
    (typeOf w cls = B.type → derived.is cls = false →
      objectIssubclass rt (fuel + 1) derived cls w = recursiveIssubclass rt derived cls w) ∧
    (typeOf w cls ≠ B.type → unionCheck w cls = true →
      objectIssubclass rt (fuel + 1) derived cls w =
        objectIssubclass.anyTuple rt fuel derived (unionArgs w cls) w) ∧
    (∀ xs, typeOf w cls ≠ B.type → unionCheck w cls = false → tupleOf w cls = some xs →
      objectIssubclass rt (fuel + 1) derived cls w =
        objectIssubclass.anyTuple rt fuel derived xs w) ∧
    (typeOf w cls ≠ B.type → unionCheck w cls = false → tupleOf w cls = none →
      objectIssubclass rt (fuel + 1) derived cls w =
        match lookupSpecial rt cls "__subclasscheck__" w with
        | .err e w1 => .err e w1
        | .ok (some checker) w1 =>
          match rt.call checker [derived] [] w1 with
          | .ok r w2 => rt.isTrue r w2
          | .err e w2 => .err e w2
        | .ok none w1 => recursiveIssubclass rt derived cls w1) ∧
    objectIssubclass.anyTuple rt fuel derived [] w = .ok false w ∧
    (∀ x xs, objectIssubclass.anyTuple rt fuel derived (x :: xs) w =
      match objectIssubclass rt fuel derived x w with
      | .ok true w1 => .ok true w1
      | .ok false w1 => objectIssubclass.anyTuple rt fuel derived xs w1
      | .err e w1 => .err e w1)

theorem issubclassExact_proven : IssubclassExact := by
  intro rt fuel derived cls w
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun ht hu => ?_, fun xs ht hu hx => ?_,
    fun ht hu hx => ?_, ?_, fun x xs => ?_⟩
  · simp [objectIssubclass, h1, h2]
  · simp [objectIssubclass, h1, h2]
  · have ht' : (typeOf w cls == B.type) = false := by simp [ht]
    simp [objectIssubclass, ht, hu, tupleOf]
  · have ht' : (typeOf w cls == B.type) = false := by simp [ht]
    simp [objectIssubclass, ht, hu, hx]
  · have ht' : (typeOf w cls == B.type) = false := by simp [ht]
    simp only [objectIssubclass, M.bind_app, getW_app, ht', hu, hx, Bool.false_eq_true,
      ite_false]
    cases lookupSpecial rt cls "__subclasscheck__" w with
    | err e w1 => rfl
    | ok ch w1 =>
      cases ch with
      | none => rfl
      | some checker =>
        simp only [M.bind_app]
        cases rt.call checker [derived] [] w1 <;> rfl
  · simp [objectIssubclass.anyTuple]
  · simp only [objectIssubclass.anyTuple, M.bind_app]
    cases objectIssubclass rt fuel derived x w with
    | err e w1 => rfl
    | ok b w1 => cases b <;> rfl

/-! ## `PySequence_Check`, `PySequence_Size` -/

/-- **`PySequence_Check` and `PySequence_Size`, every branch.** `PySequence_Check`
(`Objects/abstract.c:1680-1687`) is false for a `dict` (or subclass) and otherwise true exactly
when the type has `tp_as_sequence` with `sq_item`. `PySequence_Size` (`:1689-1710`) calls
`sq_length` when the type has one (its result or exception is final); without it, a type with
`mp_length` is the `TypeError` `<type> is not a sequence`, and anything else is
`object of type '<type>' has no len()`. -/
def SequenceSizeExact : Prop :=
  ∀ (rt : Rt) (s : Val) (w : World),
    pySequenceCheck w s = ((dictOf w s).isNone &&
      (hasGroup w (typeOf w s) .sequence && (slotOf w (typeOf w s) .sq_item).isSome)) ∧
    (∀ f, slotIn w s .sq_length = some f → pySequenceSize rt s w = callLen rt f s w) ∧
    (slotIn w s .sq_length = none → (slotIn w s .mp_length).isSome = true →
      pySequenceSize rt s w =
        .err (.exc B.TypeError (trunc 200 (typeName w s) ++ " is not a sequence") none) w) ∧
    (slotIn w s .sq_length = none → slotIn w s .mp_length = none →
      pySequenceSize rt s w = .err (.exc B.TypeError
        ("object of type '" ++ trunc 200 (typeName w s) ++ "' has no len()") none) w)

theorem sequenceSizeExact_proven : SequenceSizeExact := by
  intro rt s w
  refine ⟨?_, fun f h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · unfold pySequenceCheck slotIn
    cases h : hasGroup w (typeOf w s) .sequence <;> simp [h, Slot.group]
  · simp [pySequenceSize, h]
  · cases hm : slotIn w s .mp_length with
    | none => simp [hm] at h2
    | some g => simp [pySequenceSize, h1, hm, typeErr, raiseC]
  · simp [pySequenceSize, h1, h2, typeErr, raiseC]

/-! ## `PySequence_Concat`, `PySequence_Repeat` and their in-place forms -/

theorem firstAnswer_eq_binaryOp1 (rt : Rt) (a b : Val) (sl : Slot) (w : World) :
    firstAnswer rt sl a b (binopCandidates w a b sl) w = binaryOp1 rt a b sl w :=
  (binaryOp1Candidates_proven rt a b sl w).symm

/-- **`PySequence_Concat`, every branch** (`Objects/abstract.c:1720-1744`): the left operand's
`sq_concat` when its type has one (result or exception final, the right operand never asked);
otherwise, only when both operands pass `PySequence_Check`, the `+` number slots in `binary_op1`
order (an answer or exception final); a declined `+`, or operands that are not both sequences,
give the `TypeError` `'<type>' object can't be concatenated` with the name read after the
calls. -/
def SequenceConcatExact : Prop :=
  ∀ (rt : Rt) (s o : Val) (w : World),
    (∀ f, slotIn w s .sq_concat = some f → pySequenceConcat rt s o w = callSqConcat rt f s o w) ∧
    (slotIn w s .sq_concat = none →
      pySequenceConcat rt s o w =
        match (if pySequenceCheck w s && pySequenceCheck w o then
            firstAnswer rt .nb_add s o (binopCandidates w s o .nb_add) w
          else .ok .notImpl w) with
        | .ok .notImpl w1 => .err (.exc B.TypeError
            ("'" ++ trunc 200 (typeName w1 s) ++ "' object can't be concatenated") none) w1
        | .ok x w1 => .ok x w1
        | .err e w1 => .err e w1)

theorem sequenceConcatExact_proven : SequenceConcatExact := by
  intro rt s o w
  refine ⟨fun f h => ?_, fun h => ?_⟩
  · simp [pySequenceConcat, h]
  · simp only [pySequenceConcat, M.bind_app, getW_app, h]
    by_cases hc : (pySequenceCheck w s && pySequenceCheck w o) = true
    · simp only [hc, ite_true, firstAnswer_eq_binaryOp1, M.bind_app]
      cases binaryOp1 rt s o .nb_add w with
      | err e w1 => rfl
      | ok x w1 => cases x <;> simp [typeErr, raiseC]
    · simp [hc, typeErr, raiseC]

/-- **`PySequence_Repeat`, every branch** (`Objects/abstract.c:1746-1775`): `sq_repeat` with the
`Py_ssize_t` count when the type has one; otherwise, for a sequence, the `*` number slots in
`binary_op1` order on `(o, int(count))`; a declined `*`, or a non-sequence, is the `TypeError`
`'<type>' object can't be repeated` with the name read after the calls. -/
def SequenceRepeatExact : Prop :=
  ∀ (rt : Rt) (o : Val) (count : Int) (w : World),
    (∀ f, slotIn w o .sq_repeat = some f → pySequenceRepeat rt o count w = callSqRepeat f o count w) ∧
    (slotIn w o .sq_repeat = none →
      pySequenceRepeat rt o count w =
        match (if pySequenceCheck w o then
            firstAnswer rt .nb_multiply o (.int count) (binopCandidates w o (.int count) .nb_multiply) w
          else .ok .notImpl w) with
        | .ok .notImpl w1 => .err (.exc B.TypeError
            ("'" ++ trunc 200 (typeName w1 o) ++ "' object can't be repeated") none) w1
        | .ok x w1 => .ok x w1
        | .err e w1 => .err e w1)

theorem sequenceRepeatExact_proven : SequenceRepeatExact := by
  intro rt o count w
  refine ⟨fun f h => ?_, fun h => ?_⟩
  · simp [pySequenceRepeat, h]
  · simp only [pySequenceRepeat, M.bind_app, getW_app, h]
    by_cases hc : pySequenceCheck w o = true
    · simp only [hc, ite_true, firstAnswer_eq_binaryOp1, M.bind_app]
      cases binaryOp1 rt o (.int count) .nb_multiply w with
      | err e w1 => rfl
      | ok x w1 => cases x <;> simp [typeErr, raiseC]
    · simp [hc, typeErr, raiseC]

/-- **`PySequence_InPlaceConcat`, every branch** (`Objects/abstract.c:1777-1804`):
`sq_inplace_concat`, else `sq_concat` (either final); otherwise, only for two sequences, the left
operand's in-place slot `nb_inplace_add` and then the `+` slots in `binary_op1` order; a declined
`+=`, or operands that are not both sequences, give the `TypeError`
`'<type>' object can't be concatenated`. -/
def SequenceInPlaceConcatExact : Prop :=
  ∀ (rt : Rt) (s o : Val) (w : World),
    (∀ f, slotIn w s .sq_inplace_concat = some f →
      pySequenceInPlaceConcat rt s o w = callSqInplaceConcat rt f s o w) ∧
    (∀ f, slotIn w s .sq_inplace_concat = none → slotIn w s .sq_concat = some f →
      pySequenceInPlaceConcat rt s o w = callSqConcat rt f s o w) ∧
    (slotIn w s .sq_inplace_concat = none → slotIn w s .sq_concat = none →
      pySequenceInPlaceConcat rt s o w =
        match (if pySequenceCheck w s && pySequenceCheck w o then
            match inplaceFirst rt s o .nb_inplace_add w with
            | .ok .notImpl w1 => firstAnswer rt .nb_add s o (binopCandidates w1 s o .nb_add) w1
            | .ok x w1 => .ok x w1
            | .err e w1 => .err e w1
          else .ok .notImpl w) with
        | .ok .notImpl w1 => .err (.exc B.TypeError
            ("'" ++ trunc 200 (typeName w1 s) ++ "' object can't be concatenated") none) w1
        | .ok x w1 => .ok x w1
        | .err e w1 => .err e w1)

theorem sequenceInPlaceConcatExact_proven : SequenceInPlaceConcatExact := by
  intro rt s o w
  refine ⟨fun f h => ?_, fun f h1 h2 => ?_, fun h1 h2 => ?_⟩
  · simp [pySequenceInPlaceConcat, h]
  · simp [pySequenceInPlaceConcat, h1, h2]
  · simp only [pySequenceInPlaceConcat, M.bind_app, getW_app, h1, h2]
    by_cases hc : (pySequenceCheck w s && pySequenceCheck w o) = true
    · simp only [hc, ite_true, firstAnswer_eq_binaryOp1, M.bind_app, binaryIop1_spec]
      cases inplaceFirst rt s o .nb_inplace_add w with
      | err e w1 => rfl
      | ok x w1 =>
        cases x
        case notImpl =>
          cases hb : binaryOp1 rt s o .nb_add w1 with
          | err e w2 => simp [hb]
          | ok y w2 => cases y <;> simp [hb, typeErr, raiseC]
        all_goals simp
    · simp [hc, typeErr, raiseC]

/-- **`PySequence_InPlaceRepeat`, every branch** (`Objects/abstract.c:1806-1838`):
`sq_inplace_repeat`, else `sq_repeat` (either final, with the `Py_ssize_t` count); otherwise, for a
sequence, `nb_inplace_multiply` of the operand and then the `*` slots in `binary_op1` order on
`(o, int(count))`; a declined `*=`, or a non-sequence, is the `TypeError`
`'<type>' object can't be repeated`. -/
def SequenceInPlaceRepeatExact : Prop :=
  ∀ (rt : Rt) (o : Val) (count : Int) (w : World),
    (∀ f, slotIn w o .sq_inplace_repeat = some f →
      pySequenceInPlaceRepeat rt o count w = callSqInplaceRepeat f o count w) ∧
    (∀ f, slotIn w o .sq_inplace_repeat = none → slotIn w o .sq_repeat = some f →
      pySequenceInPlaceRepeat rt o count w = callSqRepeat f o count w) ∧
    (slotIn w o .sq_inplace_repeat = none → slotIn w o .sq_repeat = none →
      pySequenceInPlaceRepeat rt o count w =
        match (if pySequenceCheck w o then
            match inplaceFirst rt o (.int count) .nb_inplace_multiply w with
            | .ok .notImpl w1 =>
              firstAnswer rt .nb_multiply o (.int count)
                (binopCandidates w1 o (.int count) .nb_multiply) w1
            | .ok x w1 => .ok x w1
            | .err e w1 => .err e w1
          else .ok .notImpl w) with
        | .ok .notImpl w1 => .err (.exc B.TypeError
            ("'" ++ trunc 200 (typeName w1 o) ++ "' object can't be repeated") none) w1
        | .ok x w1 => .ok x w1
        | .err e w1 => .err e w1)

theorem sequenceInPlaceRepeatExact_proven : SequenceInPlaceRepeatExact := by
  intro rt o count w
  refine ⟨fun f h => ?_, fun f h1 h2 => ?_, fun h1 h2 => ?_⟩
  · simp [pySequenceInPlaceRepeat, h]
  · simp [pySequenceInPlaceRepeat, h1, h2]
  · simp only [pySequenceInPlaceRepeat, M.bind_app, getW_app, h1, h2]
    by_cases hc : pySequenceCheck w o = true
    · simp only [hc, ite_true, firstAnswer_eq_binaryOp1, M.bind_app, binaryIop1_spec]
      cases inplaceFirst rt o (.int count) .nb_inplace_multiply w with
      | err e w1 => rfl
      | ok x w1 =>
        cases x
        case notImpl =>
          cases hb : binaryOp1 rt o (.int count) .nb_multiply w1 with
          | err e w2 => simp [hb]
          | ok y w2 => cases y <;> simp [hb, typeErr, raiseC]
        all_goals simp
    · simp [hc, typeErr, raiseC]

end PyLean.TypeObj
