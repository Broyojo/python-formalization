import PyLean.UnicodeObj.FormatStrMap
import PyLean.UnicodeObj.FormatStrTwin

/-!
Concrete values of the `str.format` rows of Objects/stringlib/unicode_format.h, each one printed by
python3 3.15.2. Each group rejects functions that would be wrong for that row (named in the
comment); the general theorems are `FormatterTwin`, `FieldNameSplitSpec`, `FormatMapSpec` and
`FormatterParserSpec`.
-/

namespace PyLean.UnicodeObj

open PyLean
open PyLean.TextLibs.StringMod (fFormat defaultSelf)

set_option synthInstance.maxSize 1024

private def fmt (s : String) (args : List GObj) (kw : List (Str × GObj) := []) : Py Str :=
  doStringFormat (lit s) args (kwOf kw)

/-! `autonumber_state_error`: no check, the two messages swapped, an error for manual after manual. -/
theorem wit_autonumber :
    fmt "{}{1}" [.int 1, .int 2] =
      .error (.valueError "cannot switch from automatic field numbering to manual field specification") ∧
    fmt "{1}{}" [.int 1, .int 2] =
      .error (.valueError "cannot switch from manual field specification to automatic field numbering") ∧
    fmt "{1}{0}" [.int 1, .int 2] = .ok (lit "21") ∧
    fmt "{}{}" [.int 1, .int 2] = .ok (lit "12") := by decide +kernel

/-! `getattr`: the object itself, an item lookup, an error for every name. -/
theorem wit_getattr :
    fmt "{0.real}" [.int 5] = .ok (lit "5") ∧
    fmt "{0.imag}" [.int 5] = .ok (lit "0") ∧
    fmt "{0.x}" [.int 5] = .error (.named "AttributeError" "'int' object has no attribute 'x'") := by
  decide +kernel

/-! `getitem_sequence`: the whole object, the index off by one, no range check, a tuple's
`IndexError` reworded as the args tuple's (`'{0[5]}'.format((1, 2))`, `'{0[5][0]}'.format((1, 2))`,
`'{a[5]}'.format(a=(1,))` all raise `tuple index out of range` on 3.15.2). -/
theorem wit_getitem_sequence :
    fmt "{0[1]}" [.str (lit "abc")] = .ok (lit "b") ∧
    fmt "{0[5]}" [.str (lit "abc")] = .error (.indexError "string index out of range") ∧
    fmt "{0[1]}" [.tuple [.int 7, .int 8]] = .ok (lit "8") ∧
    fmt "{0[5]}" [.tuple [.int 1, .int 2]] = .error (.indexError "tuple index out of range") ∧
    fmt "{0[5][0]}" [.tuple [.int 1, .int 2]] = .error (.indexError "tuple index out of range") ∧
    fmt "{a[5]}" [] [(lit "a", .tuple [.int 1])] = .error (.indexError "tuple index out of range") := by
  decide +kernel

/-! `getitem_idx`: `PySequence_GetItem` for every object (`dict is not a sequence`), an int key
passed as a str, any object subscriptable. -/
theorem wit_getitem_idx :
    fmt "{0[1]}" [.dict []] = .error (.keyError "1") ∧
    fmt "{0[1]}" [.int 5] = .error (.typeError "'int' object is not subscriptable") ∧
    fmt "{0[0]}" [.none] = .error (.typeError "'NoneType' object is not subscriptable") := by
  decide +kernel

/-! `getitem_str`: the key read as an int, a missing key ignored, str indices accepted. -/
theorem wit_getitem_str :
    fmt "{0[a]}" [.dict [(lit "a", .int 3)]] = .ok (lit "3") ∧
    fmt "{0[b]}" [.dict [(lit "a", .int 3)]] = .error (.keyError "'b'") ∧
    fmt "{0[a]}" [.str (lit "xy")] = .error (.typeError "string indices must be integers, not 'str'") ∧
    fmt "{0[a]}" [.int 5] = .error (.typeError "'int' object is not subscriptable") := by
  decide +kernel

/-! `get_field_object`: the IndexError of the tuple, the rewrite applied to a nested lookup too, a
name looked up without keywords, the walk of the rest dropped, the recursion error for a third
field. `Formatter` itself gives `tuple index out of range` for `'{5}'`, `CWorded` C's message. -/
theorem wit_get_field_object :
    fmt "{5}" [.int 1] = .error (.indexError "Replacement index 5 out of range for positional args tuple") ∧
    fFormat fbU (defaultSelf fbU) (.str (lit "{5}")) [.int 1] [] = .error (.indexError "tuple index out of range") ∧
    fFormat fbU cFormatter (.str (lit "{5}")) [.int 1] [] =
      .error (.indexError "Replacement index 5 out of range for positional args tuple") ∧
    fmt "{0[5]}" [.tuple [.int 1, .int 2]] = .error (.indexError "tuple index out of range") ∧
    fmt "{}{}{}" [.int 1, .int 2, .int 3] = .ok (lit "123") ∧
    fmt "{a}" [.int 1] = .error (.keyError "'a'") ∧
    fmt "{a}" [.int 1] [(lit "a", .int 2)] = .ok (lit "2") ∧
    fmt "{0[0].real}" [.tuple [.int 4]] = .ok (lit "4") := by decide +kernel

/-! `do_conversion`: `!r` as `!s`, `!a` as `!r`, the unknown character written raw; the bounds of
`%c` (32 and 127 are hex, 33 and 126 are not) and `%x` against `%X` or padding, each printed by
3.15.2 for `'{0!' + chr(c) + '}'.format(1)`. -/
theorem wit_do_conversion :
    fmt "{0!r}" [.str (lit "a")] = .ok (lit "'a'") ∧
    fmt "{0!s}" [.str (lit "a")] = .ok (lit "a") ∧
    fmt "{0!a}" [.str [0xe9]] = .ok (lit "'\\xe9'") ∧
    fmt "{0!z}" [.int 1] = .error (.valueError "Unknown conversion specifier z") ∧
    doStringFormat (lit "{0!" ++ [1] ++ lit "}") [.int 1] Option.none =
      .error (.valueError "Unknown conversion specifier \\x1") := by decide +kernel

private def convAt (c : Nat) : Py Str := doStringFormat [123, 48, 33, c, 125] [.int 1] Option.none

theorem wit_do_conversion_bounds :
    convAt 31 = .error (.valueError "Unknown conversion specifier \\x1f") ∧
    convAt 32 = .error (.valueError "Unknown conversion specifier \\x20") ∧
    convAt 33 = .error (.valueError "Unknown conversion specifier !") ∧
    convAt 126 = .error (.valueError "Unknown conversion specifier ~") ∧
    convAt 127 = .error (.valueError "Unknown conversion specifier \\x7f") ∧
    convAt 128 = .error (.valueError "Unknown conversion specifier \\x80") ∧
    convAt 0xff = .error (.valueError "Unknown conversion specifier \\xff") ∧
    convAt 0x100 = .error (.valueError "Unknown conversion specifier \\x100") ∧
    convAt 0x10ffff = .error (.valueError "Unknown conversion specifier \\x10ffff") := by
  decide +kernel

/-! `do_string_format_map`: `format()` with an empty tuple (IndexError), positional fields read
from the mapping, the mapping ignored. -/
theorem wit_format_map :
    doStringFormatMap (lit "{a}") (dictKw [(lit "a", .int 1)]) = .ok (lit "1") ∧
    doStringFormatMap (lit "{0}") (dictKw []) = .error posErr ∧
    doStringFormatMap (lit "{}") (dictKw []) = .error posErr ∧
    doStringFormatMap (lit "{b}") (dictKw [(lit "a", .int 1)]) = .error (.keyError "'b'") := by
  decide +kernel

/-! `formatteriter_next` and `formatter_parser`: `StopIteration` for ever after an error, the
escaped brace dropped from the literal, `None` for an empty spec; a non-str accepted. -/
theorem wit_formatter_parser :
    iterSteps formatteriterNext 3 (lit "a{0!r:>3}b") =
      [.ok (some (lit "a", some (lit "0"), some (lit ">3"), some (lit "r"))),
       .ok (some (lit "b", Option.none, Option.none, Option.none)), .ok Option.none] ∧
    iterSteps formatteriterNext 3 (lit "a{{b") =
      [.ok (some (lit "a{", Option.none, Option.none, Option.none)),
       .ok (some (lit "b", Option.none, Option.none, Option.none)), .ok Option.none] ∧
    iterSteps formatteriterNext 3 (lit "x}y{") =
      [.error (.valueError "Single '}' encountered in format string"),
       .error (.valueError "Single '{' encountered in format string"), .ok Option.none] ∧
    iterSteps formatteriterNext 2 (lit "{0}") =
      [.ok (some ([], some (lit "0"), some [], Option.none)), .ok Option.none] ∧
    formatterParserC (.int 5) = .error (.typeError "expected str, got int") := by decide +kernel

/-! `formatteriter_next` after a `parse_field` error, as 3.15.2 prints them: resuming with nothing
left, at the `{` instead of after it, or one character later each fail. -/
theorem wit_formatter_parser_resume :
    iterSteps formatteriterNext 4 (lit "{a{b}c") =
      [.error (.valueError "unexpected '{' in field name"),
       .error (.valueError "Single '}' encountered in format string"),
       .ok (some (lit "c", Option.none, Option.none, Option.none)), .ok Option.none] ∧
    iterSteps formatteriterNext 4 (lit "{0[{]{b}c") =
      [.error (.valueError "unexpected '{' in field name"),
       .error (.valueError "Single '}' encountered in format string"),
       .ok (some (lit "c", Option.none, Option.none, Option.none)), .ok Option.none] ∧
    iterSteps formatteriterNext 4 (lit "{0!rx}y") =
      [.error (.valueError "expected ':' after conversion specifier"),
       .error (.valueError "Single '}' encountered in format string"),
       .ok (some (lit "y", Option.none, Option.none, Option.none)), .ok Option.none] ∧
    iterSteps formatteriterNext 4 (lit "ab}c}}d") =
      [.error (.valueError "Single '}' encountered in format string"),
       .ok (some (lit "c}", Option.none, Option.none, Option.none)),
       .ok (some (lit "d", Option.none, Option.none, Option.none)), .ok Option.none] ∧
    iterSteps formatteriterNext 2 (lit "{0!r") =
      [.error (.valueError "unmatched '{' in format spec"), .ok Option.none] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! `_FieldNameIterator_attr`, `_FieldNameIterator_item`, `FieldNameIterator_next`,
`fieldnameiter_next`, `formatter_field_name_split`: an eager split (raising at once), item keys
always str, an empty attribute accepted, a missing `]` accepted, a non-str accepted. -/
theorem wit_field_name_split :
    formatterFieldNameSplitC (.str (lit "0.a[1]")) = .ok (.inl 0, lit ".a[1]") ∧
    iterSteps fieldnameiterNext 3 (lit ".a[1]") =
      [.ok (some (true, .inr (lit "a"))), .ok (some (false, .inl 1)), .ok Option.none] ∧
    formatterFieldNameSplitC (.str (lit "x[ab]")) = .ok (.inr (lit "x"), lit "[ab]") ∧
    iterSteps fieldnameiterNext 2 (lit "[ab]") = [.ok (some (false, .inr (lit "ab"))), .ok Option.none] ∧
    formatterFieldNameSplitC (.str (lit "a.")) = .ok (.inr (lit "a"), lit ".") ∧
    iterSteps fieldnameiterNext 2 (lit ".") =
      [.error (.valueError "Empty attribute in format string"), .ok Option.none] ∧
    iterSteps fieldnameiterNext 2 (lit "[x") =
      [.error (.valueError "Missing ']' in format string"), .ok Option.none] ∧
    formatterFieldNameSplitC (.str []) = .ok (.inr [], []) ∧
    formatterFieldNameSplitC (.int 5) = .error (.typeError "expected str, got int") := by
  decide +kernel

end PyLean.UnicodeObj
