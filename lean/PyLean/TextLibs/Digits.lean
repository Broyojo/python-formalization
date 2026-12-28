/-! The limit of the interpreter for the text of an int (sys.int_info.default_max_str_digits): `str(n)`, `repr(n)`, `'%d' % n` and the like raise ValueError for more than 4300 digits. -/

namespace PyLean.TextLibs

/-- n has more than 4300 digits. -/
@[irreducible] def Long (n : Int) : Prop := 10 ^ 4300 ≤ n.natAbs
instance (n : Int) : Decidable (Long n) := by unfold Long; exact Nat.decLe _ _
/-- The text of that ValueError (Objects/longobject.c:33, 2131, 2213) -/
def limitMsg : String := "Exceeds the limit (4300 digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit"

end PyLean.TextLibs
