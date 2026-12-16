import PyLean.UnicodeObj.FormatStr

/-!
The two iterators of `_string`, Objects/stringlib/unicode_format.h (CPython 3.15.2), one `next` at
a time.

An iterator is its unread input. A `next` that raises leaves the input where the C code stopped
reading, and the next `next` goes on from there: `formatteriterator` and `fieldnameiterator` do not
remember that they failed. Each step returns its outcome and the input it leaves.
-/

namespace PyLean.UnicodeObj

open PyLean

/-! ## `FieldNameIterator` -/

/-- `_FieldNameIterator_attr`, unicode_format.h:213-238: the name up to `.` or `[`, or to the end
(which is allowed), and the input from that character on. It cannot fail. -/
def fieldNameIterAttr (s : Str) : Str × Str :=
  (s.takeWhile (fun c => !isFieldStop c), s.dropWhile (fun c => !isFieldStop c))

/-- `_FieldNameIterator_item`, unicode_format.h:240-271: the name up to `]`, and the input after
the `]`. With no `]` it raises `Missing ']' in format string`, having read to the end. -/
def fieldNameIterItem (s : Str) : Py Str × Str :=
  match s.dropWhile (· != 93) with
  | [] => (.error (.valueError "Missing ']' in format string"), [])
  | _ :: after => (.ok (s.takeWhile (· != 93)), after)

/-- What `FieldNameIterator_next` returns: 1 (the end) or 2 with `is_attribute`, `name_idx`
(`none` for -1) and the name. -/
inductive FNStep where
  | done
  | step (isAttr : Bool) (idx : Option Nat) (name : Str)
  deriving Repr, DecidableEq

def emptyAttrError : PyExc := .valueError "Empty attribute in format string"

/-- `FieldNameIterator_next`, unicode_format.h:273-311. At the end, 1. A `.` reads an attribute
name and sets `name_idx` to -1; a `[` reads an item name and `get_integer` of it (its `ValueError`
first); any other character raises. Then an empty name raises. -/
def fieldNameIterNext : Str → Py FNStep × Str
  | [] => (.ok .done, [])
  | c :: t =>
    if c == 46 then
      let (name, rest) := fieldNameIterAttr t
      if name.isEmpty then (.error emptyAttrError, rest) else (.ok (.step true Option.none name), rest)
    else if c == 91 then
      match fieldNameIterItem t with
      | (.error e, rest) => (.error e, rest)
      | (.ok name, rest) =>
        match fieldInteger name with
        | .error e => (.error e, rest)
        | .ok idx =>
          if name.isEmpty then (.error emptyAttrError, rest) else (.ok (.step false idx name), rest)
    else
      (.error (.valueError "Only '.' or '[' may follow ']' in format field specifier"), t)

/-- `fieldnameiter_next`, unicode_format.h:1155-1194: `StopIteration` (`none`) or the error of
`FieldNameIterator_next`; else `(is_attr, value)` with `value` the int `name_idx` when it is not
-1, else the name as a str. -/
def fieldnameiterNext (r : Str) : Py (Option (Bool × (Nat ⊕ Str))) × Str :=
  match fieldNameIterNext r with
  | (.error e, r') => (.error e, r')
  | (.ok .done, r') => (.ok Option.none, r')
  | (.ok (.step isAttr idx name), r') =>
    (.ok (some (isAttr, match idx with
      | some n => .inl n
      | Option.none => .inr name)), r')

/-- `field_name_split`, unicode_format.h:320-389, with `auto_number` NULL (the `if
(auto_number)` block skipped): the part before the first `.` or `[`, `get_integer` of it (its
`ValueError`), and the rest. -/
def fieldNameSplitNull (s : Str) : Py (Str × Option Nat × Str) := do
  let first := s.takeWhile (fun c => !isFieldStop c)
  let rest := s.dropWhile (fun c => !isFieldStop c)
  let idx ← fieldInteger first
  .ok (first, idx, rest)

/-- `_string.formatter_field_name_split(o)`, unicode_format.h:1239-1284: `expected str, got %s`
for anything but a str; else `field_name_split` with `auto_number` NULL, and the pair of the first
part (an int when `first_idx` is not -1, else the str, which may be empty) and the iterator over
the rest, which has not been read. -/
def formatterFieldNameSplitC : GObj → Py ((Nat ⊕ Str) × Str)
  | .str s => do
    let (first, idx, rest) ← fieldNameSplitNull s
    match idx with
    | some n => .ok (.inl n, rest)
    | Option.none => .ok (.inr first, rest)
  | o => .error (expectedStr o)

/-! ## `MarkupIterator` with the input an error leaves -/

/-- Where the loop of `parse_field` that reads the field name, unicode_format.h:571-590, leaves
the input when it raises at a `{`: after the `{`. A `[` skips to the `]`. `none` when the loop
stops at `}`, `:`, `!` or the end. -/
def fieldNameBraceRest : Nat → List Nat → Option (List Nat)
  | 0, _ => Option.none
  | _ + 1, [] => Option.none
  | fuel + 1, x :: t =>
    if x == 123 then some t
    else if x == 91 then fieldNameBraceRest fuel (t.dropWhile (· != 93))
    else if x == 125 || x == 58 || x == 33 then Option.none
    else fieldNameBraceRest fuel t

/-- Where `parse_field`, unicode_format.h:554-650, leaves the input when it raises: after the `{`
in a field name; after the character that should have been `:` after a conversion; else at the
end (`end of string while looking for conversion specifier`, `unmatched '{' in format spec`,
`expected '}' before end of string` are all raised at the end). -/
def parseFieldErrRest (t : List Nat) : List Nat :=
  match fieldNameBraceRest (t.length + 1) t with
  | some r => r
  | Option.none =>
    match fieldNameScan (t.length + 1) t [] 0 with
    | .ok (_, 33, _ :: c2 :: r) => if c2 == 125 || c2 == 58 then [] else r
    | _ => []

/-- `MarkupIterator_next`, unicode_format.h:675-761, with the input it leaves, also on error: a
single `}` raises with the input after it, a single `{` at the end with nothing left, and an error
of `parse_field` where `parse_field` stopped. The outcome is `markupNext`'s (`markupNextSt_fst`). -/
def markupNextSt (s : List Nat) : Py (Option (Str × Option MField)) × List Nat :=
  if s.isEmpty then (.ok Option.none, s) else
  let lit0 := s.takeWhile (fun c => !isBrace c)
  match s.dropWhile (fun c => !isBrace c) with
  | [] => (.ok (some (lit0, Option.none)), [])
  | c :: t =>
    match t with
    | [] =>
      if c == 125 then (.error (.valueError "Single '}' encountered in format string"), [])
      else (.error (.valueError "Single '{' encountered in format string"), [])
    | n :: r =>
      if c == 125 && c != n then (.error (.valueError "Single '}' encountered in format string"), t)
      else if c == n then (.ok (some (lit0 ++ [c], Option.none)), r)
      else
        match parseField t with
        | .ok (f, rest) => (.ok (some (lit0, some f)), rest)
        | .error e => (.error e, parseFieldErrRest t)

/-- `formatteriter_next`, unicode_format.h:996-1060: the error of `MarkupIterator_next`, or
`StopIteration` (`none`) at the end, else the tuple of `parserItem` (literal; field name or
`None`; spec, `''` for a field with none, `None` with no field; conversion or `None`). -/
def formatteriterNext (s : List Nat) : Py (Option ParserItem) × List Nat :=
  match markupNextSt s with
  | (.error e, r) => (.error e, r)
  | (.ok Option.none, r) => (.ok Option.none, r)
  | (.ok (some (lit, field)), r) => (.ok (some (parserItem lit field)), r)

/-- `_string.formatter_parser(o)`, unicode_format.h:1103-1123: `expected str, got %s` for anything
but a str; else a new iterator over the whole string, nothing read yet. -/
def formatterParserC : GObj → Py (List Nat)
  | .str s => .ok s
  | o => .error (expectedStr o)

/-- `n` calls of `next` on an iterator, each from where the last one left the input. -/
def iterSteps {σ α : Type} (next : σ → Py (Option α) × σ) : Nat → σ → List (Py (Option α))
  | 0, _ => []
  | n + 1, s => let (r, s') := next s; r :: iterSteps next n s'

/-- A `for` loop over an iterator: the items up to the first `StopIteration` or exception, and the
exception. `fuel` bounds the steps. -/
def iterRun {σ α : Type} (next : σ → Py (Option α) × σ) : Nat → σ → List α × Option PyExc
  | 0, _ => ([], some .modelFuel)
  | n + 1, s =>
    match next s with
    | (.error e, _) => ([], some e)
    | (.ok Option.none, _) => ([], Option.none)
    | (.ok (some a), s') => let r := iterRun next n s'; (a :: r.1, r.2)

end PyLean.UnicodeObj
