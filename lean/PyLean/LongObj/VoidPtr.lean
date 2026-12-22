import PyLean.LongObj.Binop

/-!
`PyLong_AsVoidPtr`, longobject.c:1525-1555, on every argument (64-bit `long`, the
`SIZEOF_VOID_P <= SIZEOF_LONG` branch at :1527-1535).
-/

namespace PyLean.LongObj

open PyLean PyLean.MathInt PyLean.Registry

/-- `PyLong_AsVoidPtr(vv)`, longobject.c:1525-1555, as the pointer's bit pattern: a negative
int goes through `PyLong_AsLong` (:1530-1531), anything else (a nonnegative int, or a non-int,
which `PyLong_AsUnsignedLong` refuses at :766-769) through `PyLong_AsUnsignedLong`
(:1533-1534); `x == -1 && PyErr_Occurred()` returns `NULL` with the error (:1552-1553). A
`NULL` argument is outside Python. -/
def asVoidPtrObj {α : Type} : Obj α → Py Nat
  | .int v => asVoidPtr v
  | .other _ => .error (.typeError "an integer is required")

/-- `PyLong_AsVoidPtr` on every argument: `TypeError('an integer is required')` for a non-int,
whatever its `__index__`; the two's-complement bit pattern for every int from `LONG_MIN` to
`ULONG_MAX`; `OverflowError` with `PyLong_AsLong`'s message below `LONG_MIN` and with
`PyLong_AsUnsignedLong`'s above `ULONG_MAX`. -/
def VoidPtrAll : Prop :=
  (∀ a : Int, ∀ {α : Type}, asVoidPtrObj (.int (Long.ofInt a) : Obj α) =
    if a < 0 then
      (if -(2 ^ 63 : Int) ≤ a then .ok (a % 2 ^ 64).toNat
       else .error (.overflowError "Python int too large to convert to C long"))
    else if a < 2 ^ 64 then .ok a.toNat
    else .error (.overflowError "Python int too large to convert to C unsigned long")) ∧
  (∀ {α : Type} (o : α), asVoidPtrObj (.other o : Obj α) = .error (.typeError "an integer is required"))

theorem voidPtrAll_proven : VoidPtrAll := by
  refine ⟨fun a α => ?_, fun o => rfl⟩
  show asVoidPtr (Long.ofInt a) = _
  unfold asVoidPtr
  have hneg : (Long.ofInt a).neg = decide (a < 0) := rfl
  by_cases hn : a < 0
  · have h0 : (Long.ofInt a).neg = true := by rw [hneg]; exact decide_eq_true hn
    rw [if_pos h0, asLong_spec, if_pos hn]
    by_cases hr : -(2 ^ 63 : Int) ≤ a
    · rw [if_pos ⟨hr, by omega⟩, if_pos hr]
    · rw [if_neg (by omega), if_neg hr]
  · have h0 : (Long.ofInt a).neg = false := by rw [hneg]; exact decide_eq_false hn
    rw [if_neg (by simp [h0]), asUnsignedLong_spec, if_neg hn, if_neg hn]

def entriesVoidPtr : List Entry := [
  { id := "longobj-void-ptr", pyFile := "Objects/longobject.c", pyFns := ["PyLong_AsVoidPtr"]
    statement := "PyLong_AsVoidPtr raises TypeError('an integer is required') for every non-int (whatever its __index__), returns the 64-bit two's-complement pattern of every int from -2**63 to 2**64-1, and raises OverflowError('Python int too large to convert to C long') below -2**63 and OverflowError('Python int too large to convert to C unsigned long') at or above 2**64."
    source := "C API docs for PyLong_AsVoidPtr; longobject.c:1525-1555", status := .proven
    prop := ``VoidPtrAll, thm := some ``voidPtrAll_proven
    notes := "asVoidPtrObj mirrors :1527-1553 over Obj: PyLong_Check && negative picks PyLong_AsLong (asLong, digit-level, LongObj.Conv), else PyLong_AsUnsignedLong (asUnsignedLong, including its !PyLong_Check TypeError at :766-769). Checked on 3.15.2 with ctypes: -1 -> 0xffffffffffffffff, -2**63 -> 0x8000000000000000, -2**63-1 OverflowError C long, 2**64-1 -> 0xffffffffffffffff, 2**64 OverflowError C unsigned long, 1.5 and 'x' TypeError, True -> 1. Wrong functions rejected: PyLong_AsUnsignedLongMask semantics (2**64 would give 0, it raises), an unsigned-only conversion (-1 would raise 'can't convert negative value to unsigned int', it gives all ones), a signed-only conversion (2**63 would raise, it gives 0x8000000000000000), __index__ for non-ints (an object with __index__ returning 5 still raises TypeError since PyLong_Check fails). Difftest fn void_ptr over ints." }
]

end PyLean.LongObj
