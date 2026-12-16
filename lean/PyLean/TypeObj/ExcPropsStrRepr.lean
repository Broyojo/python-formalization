import PyLean.TypeObj.ExcPropsUnicode3

/-!
Whole-body statements for `BaseException_str`, `BaseException_repr`, `KeyError_str` and
`ImportError_repr` (`Objects/exceptions.c`, CPython 3.15.2), over every world and every
`rt : Rt`: every `__str__` and `__repr__` the code reaches is a call of `rt.str` or `rt.repr`,
which may run any code, change the world and raise. Each statement gives the result of every
branch, the call made there and the world it is made in, and passes on any raise unchanged.

The C functions pass borrowed pointers to these calls. That is a separate statement, over a
heap with reference counts: `ExcBaseStrC.lean`.
-/

namespace PyLean.TypeObj

/-- The text of a `str` result without its last character, as `PyUnicodeWriter_WriteSubstring(
writer, r, 0, PyUnicode_GET_LENGTH(r) - 1)` writes it (`Objects/exceptions.c:1943-1944`). -/
def dropLastChar (s : String) : String := String.ofList s.toList.dropLast

/-- `", "` when `hasargs` is set (`Objects/exceptions.c:1951-1955`, `:1962-1966`). -/
def argSep (hasargs : Bool) : String := if hasargs then ", " else ""

/-! ## `BaseException_str`, `Objects/exceptions.c:162-182` -/

/-- **`str(e)` is `''`, `str(args[0])` or `str(args)`** (`:169-179`), for every `rt`. With no
arguments nothing is called and the world is unchanged; with one, `PyObject_Str` of the item
is the result, its raise included; with two or more, `PyObject_Str` of the args tuple. This is
the documented behaviour of `BaseException.args` ("If str() is called on an instance of this
class, the representation of the argument(s) to the instance are returned, or the empty string
when there were no arguments"). -/
def BaseExceptionStrWhole : Prop :=
  (∀ (rt : Rt) (w : World) (v : Val), excArgs w v = [] →
    baseExceptionStr rt v w = .ok (.str "") w) ∧
  (∀ (rt : Rt) (w : World) (v x : Val), excArgs w v = [x] →
    (∀ s w', rt.str x w = .ok s w' → baseExceptionStr rt v w = .ok (.str s) w') ∧
    (∀ e w', rt.str x w = .err e w' → baseExceptionStr rt v w = .err e w')) ∧
  (∀ (rt : Rt) (w : World) (v a b : Val) (rest : List Val), excArgs w v = a :: b :: rest →
    (∀ s w', rt.str (.tuple (a :: b :: rest)) w = .ok s w' →
      baseExceptionStr rt v w = .ok (.str s) w') ∧
    (∀ e w', rt.str (.tuple (a :: b :: rest)) w = .err e w' →
      baseExceptionStr rt v w = .err e w'))

theorem baseExceptionStrWhole_proven : BaseExceptionStrWhole := by
  refine ⟨?_, ?_, ?_⟩
  · intro rt w v h
    simp [baseExceptionStr, h]
  · intro rt w v x h
    refine ⟨?_, ?_⟩
    · intro s w' hs
      simp only [baseExceptionStr, M.bind_app, getW_app, h, uMapApp, hs, M.pure_app]
    · intro e w' hs
      simp only [baseExceptionStr, M.bind_app, getW_app, h, uMapApp, hs]
  · intro rt w v a b rest h
    refine ⟨?_, ?_⟩
    · intro s w' hs
      simp only [baseExceptionStr, M.bind_app, getW_app, h, uMapApp, hs, M.pure_app]
    · intro e w' hs
      simp only [baseExceptionStr, M.bind_app, getW_app, h, uMapApp, hs]

/-! ## `BaseException_repr`, `Objects/exceptions.c:184-202` -/

/-- **`repr(e)` is `Name(repr(args[0]))` or `Name` + `repr(args)`** (`:192-199`), for every
`rt`. `Name` is `_PyType_Name` of the class, the part of `tp_name` after the last dot
(`Objects/typeobject.c:1543-1554`), read in the world before the repr runs (`:191`): a
`__repr__` that renames the class does not change it. A raise of the repr is the result. -/
def BaseExceptionReprWhole : Prop :=
  (∀ (rt : Rt) (w : World) (v x : Val), excArgs w v = [x] →
    (∀ r w', rt.repr x w = .ok r w' →
      baseExceptionRepr rt v w = .ok (.str (pyTypeName w (typeOf w v) ++ "(" ++ r ++ ")")) w') ∧
    (∀ e w', rt.repr x w = .err e w' → baseExceptionRepr rt v w = .err e w')) ∧
  (∀ (rt : Rt) (w : World) (v : Val), (∀ x, excArgs w v ≠ [x]) →
    (∀ r w', rt.repr (.tuple (excArgs w v)) w = .ok r w' →
      baseExceptionRepr rt v w = .ok (.str (pyTypeName w (typeOf w v) ++ r)) w') ∧
    (∀ e w', rt.repr (.tuple (excArgs w v)) w = .err e w' →
      baseExceptionRepr rt v w = .err e w'))

theorem baseExceptionRepr_other (rt : Rt) (w : World) (v : Val) (h : ∀ x, excArgs w v ≠ [x]) :
    baseExceptionRepr rt v w =
      (do let r ← rt.repr (.tuple (excArgs w v)); pure (Val.str (pyTypeName w (typeOf w v) ++ r)) : M Val) w := by
  simp only [baseExceptionRepr, M.bind_app, getW_app]
  all_goals (rcases hx : excArgs w v with _ | ⟨a, _ | ⟨b, u⟩⟩ <;> first | rfl | exact absurd hx (h _))

theorem baseExceptionReprWhole_proven : BaseExceptionReprWhole := by
  refine ⟨?_, ?_⟩
  · intro rt w v x h
    refine ⟨?_, ?_⟩
    · intro r w' hr
      simp only [baseExceptionRepr, M.bind_app, getW_app, h, hr, M.pure_app]
      rfl
    · intro e w' hr
      simp only [baseExceptionRepr, M.bind_app, getW_app, h, hr]
  · intro rt w v h
    refine ⟨?_, ?_⟩
    · intro r w' hr
      rw [baseExceptionRepr_other rt w v h]
      simp only [M.bind_app, hr, M.pure_app]
    · intro e w' hr
      rw [baseExceptionRepr_other rt w v h]
      simp only [M.bind_app, hr]

/-! ## `KeyError_str`, `Objects/exceptions.c:3018-3035` -/

/-- **`str(KeyError(k))` is `repr(k)`; otherwise `BaseException_str`** (`:3030-3034`): one
argument is shown with `PyObject_Repr`, no argument as `''` with nothing called, two or more as
`PyObject_Str` of the tuple. Raises pass through. -/
def KeyErrorStrWhole : Prop :=
  (∀ (rt : Rt) (w : World) (v x : Val), excArgs w v = [x] →
    (∀ s w', rt.repr x w = .ok s w' → keyErrorStr rt v w = .ok (.str s) w') ∧
    (∀ e w', rt.repr x w = .err e w' → keyErrorStr rt v w = .err e w')) ∧
  (∀ (rt : Rt) (w : World) (v : Val), excArgs w v = [] →
    keyErrorStr rt v w = .ok (.str "") w) ∧
  (∀ (rt : Rt) (w : World) (v a b : Val) (rest : List Val), excArgs w v = a :: b :: rest →
    (∀ s w', rt.str (.tuple (a :: b :: rest)) w = .ok s w' → keyErrorStr rt v w = .ok (.str s) w') ∧
    (∀ e w', rt.str (.tuple (a :: b :: rest)) w = .err e w' → keyErrorStr rt v w = .err e w'))

theorem keyErrorStrWhole_proven : KeyErrorStrWhole := by
  refine ⟨?_, ?_, ?_⟩
  · intro rt w v x h
    refine ⟨?_, ?_⟩
    · intro s w' hs
      simp only [keyErrorStr, M.bind_app, getW_app, h, uMapApp, hs, M.pure_app]
    · intro e w' hs
      simp only [keyErrorStr, M.bind_app, getW_app, h, uMapApp, hs]
  · intro rt w v h
    simp only [keyErrorStr, M.bind_app, getW_app, h]
    exact baseExceptionStrWhole_proven.1 rt w v h
  · intro rt w v a b rest h
    have hb := baseExceptionStrWhole_proven.2.2 rt w v a b rest h
    refine ⟨?_, ?_⟩
    · intro s w' hs
      simp only [keyErrorStr, M.bind_app, getW_app, h]
      exact hb.1 s w' hs
    · intro e w' hs
      simp only [keyErrorStr, M.bind_app, getW_app, h]
      exact hb.2 e w' hs

/-! ## `ImportError_repr`, `Objects/exceptions.c:1928-1981` -/

/-- **`repr(ImportError(...))` appends `name=` and `path=` to the `BaseException` repr**, for
every `rt`. With neither member set it is `BaseException_repr` (`:1932-1934`). Otherwise the
`BaseException` repr without its `)` comes first (`:1939-1948`); then `name=repr(name)` if
`name` is set in the world that repr left (`:1950-1960`), then `path=repr(path)` if `path` is
set in the world after that (`:1961-1970`), each preceded by `", "` when something precedes it
inside the parentheses: an argument (`hasargs`, read before anything runs, `:1930`) or the
`name` just written (`:1959`); then `)`. The first raise is the result. -/
def ImportErrorReprWhole : Prop :=
  (∀ (rt : Rt) (w : World) (v : Val),
    memGet (excDataOf w v) "name" = none → memGet (excDataOf w v) "path" = none →
    importErrorRepr rt v w = baseExceptionRepr rt v w) ∧
  (∀ (rt : Rt) (w : World) (v : Val),
    (memGet (excDataOf w v) "name" ≠ none ∨ memGet (excDataOf w v) "path" ≠ none) →
    let hasargs := !(excArgs w v).isEmpty
    (∀ e w1, baseExceptionRepr rt v w = .err e w1 → importErrorRepr rt v w = .err e w1) ∧
    (∀ s w1, baseExceptionRepr rt v w = .ok (.str s) w1 →
      -- neither set any more
      (memGet (excDataOf w1 v) "name" = none → memGet (excDataOf w1 v) "path" = none →
        importErrorRepr rt v w = .ok (.str (dropLastChar s ++ ")")) w1) ∧
      -- path only
      (∀ p, memGet (excDataOf w1 v) "name" = none → memGet (excDataOf w1 v) "path" = some p →
        (∀ pr w2, rt.repr p w1 = .ok pr w2 →
          importErrorRepr rt v w =
            .ok (.str (dropLastChar s ++ argSep hasargs ++ "path=" ++ pr ++ ")")) w2) ∧
        (∀ e w2, rt.repr p w1 = .err e w2 → importErrorRepr rt v w = .err e w2)) ∧
      -- name, then path read again
      (∀ n, memGet (excDataOf w1 v) "name" = some n →
        (∀ e w2, rt.repr n w1 = .err e w2 → importErrorRepr rt v w = .err e w2) ∧
        (∀ nr w2, rt.repr n w1 = .ok nr w2 →
          (memGet (excDataOf w2 v) "path" = none →
            importErrorRepr rt v w =
              .ok (.str (dropLastChar s ++ argSep hasargs ++ "name=" ++ nr ++ ")")) w2) ∧
          (∀ p, memGet (excDataOf w2 v) "path" = some p →
            (∀ pr w3, rt.repr p w2 = .ok pr w3 →
              importErrorRepr rt v w =
                .ok (.str (dropLastChar s ++ argSep hasargs ++ "name=" ++ nr ++ ", path=" ++ pr
                  ++ ")")) w3) ∧
            (∀ e w3, rt.repr p w2 = .err e w3 → importErrorRepr rt v w = .err e w3))))))

theorem importErrorRepr_set (rt : Rt) (w : World) (v : Val)
    (h : memGet (excDataOf w v) "name" ≠ none ∨ memGet (excDataOf w v) "path" ≠ none) :
    importErrorRepr rt v w =
      (do
        let r ← baseExceptionRepr rt v
        let head := match r with
          | .str s => String.ofList (s.toList.dropLast)
          | _ => ""
        let w1 ← getW
        let (s1, hasargs) ← match memGet (excDataOf w1 v) "name" with
          | some n => do
            let nr ← rt.repr n
            pure (head ++ argSep (!(excArgs w v).isEmpty) ++ "name=" ++ nr, true)
          | none => pure (head, !(excArgs w v).isEmpty)
        let w2 ← getW
        let s2 ← match memGet (excDataOf w2 v) "path" with
          | some p => do
            let pr ← rt.repr p
            pure (s1 ++ argSep hasargs ++ "path=" ++ pr)
          | none => pure s1
        pure (Val.str (s2 ++ ")")) : M Val) w := by
  have hc : ((memGet (excDataOf w v) "name").isNone && (memGet (excDataOf w v) "path").isNone)
      = false := by
    rcases h with h | h <;> cases hn : memGet (excDataOf w v) "name" <;>
      cases hp : memGet (excDataOf w v) "path" <;> simp_all
  simp only [importErrorRepr, M.bind_app, getW_app, hc, argSep]
  rfl

theorem importErrorReprWhole_proven : ImportErrorReprWhole := by
  refine ⟨?_, ?_⟩
  · intro rt w v hn hp
    simp [importErrorRepr, hn, hp]
  · intro rt w v h
    simp only
    rw [importErrorRepr_set rt w v h]
    refine ⟨?_, ?_⟩
    · intro e w1 hb
      simp only [M.bind_app, hb]
    · intro s w1 hb
      refine ⟨?_, ?_, ?_⟩
      · intro hn hp
        simp only [M.bind_app, hb, getW_app, hn, hp, M.pure_app]
        rfl
      · intro p hn hp
        refine ⟨?_, ?_⟩
        · intro pr w2 hr
          simp only [M.bind_app, hb, getW_app, hn, hp, hr, M.pure_app]
          rfl
        · intro e w2 hr
          simp only [M.bind_app, hb, getW_app, hn, hp, hr, M.pure_app]
      · intro n hn
        refine ⟨?_, ?_⟩
        · intro e w2 hr
          simp only [M.bind_app, hb, getW_app, hn, hr]
        · intro nr w2 hr
          refine ⟨?_, ?_⟩
          · intro hp
            simp only [M.bind_app, hb, getW_app, hn, hr, hp, M.pure_app]
            rfl
          · intro p hp
            refine ⟨?_, ?_⟩
            · intro pr w3 hq
              simp only [M.bind_app, hb, getW_app, hn, hr, hp, hq, M.pure_app, argSep]
              simp only [ite_true, String.append_assoc, dropLastChar]
              rfl
            · intro e w3 hq
              simp only [M.bind_app, hb, getW_app, hn, hr, hp, hq, M.pure_app]

end PyLean.TypeObj
