import PyLean.UnicodeObj.FormatEntryDoc

/-!
`int.__format__`, `int___format___impl` (Objects/longobject.c:6094-6110, CPython 3.15.2).

The body sets up an empty `_PyUnicodeWriter` (:6100), lets
`_PyLong_FormatAdvancedWriter(&writer, self, format_spec, 0, len(format_spec))`
(:6101-6104) write into it, frees the writer and returns `NULL` when that returns -1
(:6105-6108), and otherwise returns `_PyUnicodeWriter_Finish(&writer)` (:6109).
`_PyLong_FormatAdvancedWriter` (Objects/unicode_formatter.c:1828-1887) is the UnicodeObj
model `formatLongAdvancedObj`; its documented behaviour is `LongEntryDoc` (UnicodeObj,
reviewed FAITHFUL for unicode_formatter.c:1828). That model fixes the interpreter's digit
limit at its default, 4300.
-/

namespace PyLean.LongObj

open PyLean PyLean.UnicodeObj PyLean.Binary64

/-- `int___format___impl(self, format_spec)`, longobject.c:6094-6110, for a receiver of
class name `tn` (`exact` when it is `int` itself, so not `bool` or a subclass), value `v`,
`str(self)` outcome `strObj` and `float(self)` outcome `toFloat`. The writer starts empty
(:6100) and the advanced writer appends to it over the whole spec, `start = 0`,
`end = len(spec)` (:6101-6104). `fin` is the outcome of `_PyUnicodeWriter_Finish`'s final
resize (:6109). -/
def intFormatR (tn : String) (exact : Bool) (strObj : Py Str) (toFloat : Py F64) (v : Int)
    (fin : Py Unit) (spec : Str) : Py Str :=
  let writer : Str := []
  match formatLongAdvancedObj tn exact strObj toFloat v ((spec.drop 0).take spec.length) with
  | .error e => .error e
  | .ok s => fin >>= fun _ => .ok (writer ++ s)

/-- `format(x, spec)` for every int receiver (class by name and exactness, value, the
outcomes of its `__str__` and `__float__`), every spec and every outcome of the writer's
final resize: it is exactly what `_PyLong_FormatAdvancedWriter` writes, its errors returned
unchanged and before the writer is finished. For a spec written from fields the grammar
admits (`SpecFields.WF`), that is the documented behaviour: an empty spec is `str(v)` with
the 4300-digit limit for an exact int and `str(self)` for any other receiver; the integer
types `bcdoxXn` format the value; the float types go through `float(self)`, whose failure
is returned; any other type is refused with the receiver's type name. -/
def IntFormatExact : Prop :=
  (∀ (tn : String) (exact : Bool) (strObj : Py Str) (toFloat : Py F64) (v : Int)
      (fin : Py Unit) (spec : Str),
    intFormatR tn exact strObj toFloat v fin spec =
      (formatLongAdvancedObj tn exact strObj toFloat v spec >>= fun s => fin >>= fun _ => .ok s)) ∧
  ∀ (tn : String) (exact : Bool) (strObj : Py Str) (toFloat : Py F64) (v : Int)
      (d : SpecFields), d.WF →
    intFormatR tn exact strObj toFloat v (.ok ()) (renderSpec d) =
      if renderSpec d = [] then (if exact then docIntStr v else strObj)
      else docParse tn d 100 62 >>= fun f =>
        if f.type ∈ [98, 99, 100, 111, 120, 88, 110] then docInt v f
        else if f.type ∈ [101, 69, 102, 70, 103, 71, 37] then toFloat >>= fun x => docFloat x f
        else .error (unknownTypeMessage f.type tn)

theorem intFormatR_eq (tn : String) (exact : Bool) (strObj : Py Str) (toFloat : Py F64)
    (v : Int) (fin : Py Unit) (spec : Str) :
    intFormatR tn exact strObj toFloat v fin spec =
      (formatLongAdvancedObj tn exact strObj toFloat v spec >>= fun s => fin >>= fun _ => .ok s) := by
  unfold intFormatR
  rw [List.drop_zero, List.take_length]
  cases formatLongAdvancedObj tn exact strObj toFloat v spec with
  | error e => rfl
  | ok s => rfl

theorem intFormatExact_proven : IntFormatExact := by
  refine ⟨intFormatR_eq, fun tn exact strObj toFloat v d hd => ?_⟩
  rw [intFormatR_eq, ← longEntryDoc_proven tn exact strObj toFloat v d hd]
  cases formatLongAdvancedObj tn exact strObj toFloat v (renderSpec d) with
  | error e => rfl
  | ok s => rfl

end PyLean.LongObj
