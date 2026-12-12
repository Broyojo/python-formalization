import PyLean.TextLibs.PlistDate
import PyLean.TextLibs.BinasciiEq
import PyLean.TextLibs.BinasciiB64b
import PyLean.Datetime.CalendarProps
import PyLean.Datetime.Ordinal

/-!
The leaf functions of `Lib/plistlib.py`, CPython 3.15.2 (line numbers are that file's): the `UID`
methods (:80-105), `_encode_base64`/`_decode_base64` (:124-132), `_date_from_string`/
`_date_to_string` (:140-160), `_escape` (:181-191) and `_is_fmt_xml`/`_is_fmt_binary`
(:434-460, :872-873, modelled in `PlistModel.lean`).

## `UID`

A `UID`'s `data` is a plain attribute: `__init__` checks it (:81-88), but it can be reassigned to
any object afterwards (the reader and the difftest do so). `UData` is that object: an `int`
(exact, or a subclass that does not override `__repr__`, `__hash__`, `__eq__` or the
comparisons), a `bool`, or any other object `obj o`, whose `repr()`, `hash()` and `==` are the
parameters `UEnv` (each may raise; `==` returns any object). Scope limit: the class of a `UID`
is `UID` or a subclass that does not override the methods modelled here; it is given by its
`__name__`.
-/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs PyLean.Binary64

/-! ## `UID`, :80-105 -/

inductive UData where
  | int (v : Int)
  | bool (b : Bool)
  | obj (o : Nat)
  deriving Repr, DecidableEq

/-- What other objects do when `UID`'s methods use them. -/
structure UEnv where
  /-- `repr(o)` (a `TypeError` for a `__repr__` returning a non-`str` included). -/
  repr : Nat → Py String
  /-- `hash(o)`. -/
  hash : Nat → Py Int
  /-- `a == b` when one side is `obj` (both reflected tries included): the object returned. -/
  eq : UData → UData → Py UData

/-- `isinstance(data, int)` and the value. -/
def UData.intVal : UData → Option Int
  | .int v => some v
  | .bool b => some (if b then 1 else 0)
  | .obj _ => none

/-- `UID.__init__(self, data)`, :81-88: the object stored as `self.data`. -/
def uidInit (data : UData) : Py UData :=
  match data.intVal with
  | none => .error (.typeError "data must be an int")
  | some v =>
    if v ≥ 2 ^ 64 then .error (.valueError "UIDs cannot be >= 2**64")
    else if v < 0 then .error (.valueError "UIDs must be positive")
    else .ok data

/-- The int/str conversion limit, `sys.int_info.default_max_str_digits` (4300): `int.__repr__`
of an int of more digits raises (Objects/longobject.c `long_to_decimal_string_internal`). -/
def intStrLimitErr : PyExc :=
  .valueError "Exceeds the limit (4300 digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit"

/-- `repr(v)` for an `int`. -/
def intRepr (v : Int) : Py String :=
  if (toString v.natAbs).length > 4300 then .error intStrLimitErr else .ok (toString v)

/-- `repr(data)`. -/
def UData.repr (E : UEnv) : UData → Py String
  | .int v => intRepr v
  | .bool b => .ok (if b then "True" else "False")
  | .obj o => E.repr o

/-- `UID.__repr__(self)`, :93-94: `"%s(%s)" % (self.__class__.__name__, repr(self.data))`. -/
def uidRepr (E : UEnv) (clsName : String) (data : UData) : Py String := do
  let r ← data.repr E
  return clsName ++ "(" ++ r ++ ")"

/-- `UID.__reduce__(self)`, :96-97: the class (by name) and the 1-tuple `(self.data,)`. -/
def uidReduce (clsName : String) (data : UData) : String × List UData := (clsName, [data])

/-- Calling the class `cls` with the positional `args` (`copy`/`pickle` rebuild an object from
`__reduce__` this way): `UID.__init__` takes exactly one argument. -/
def uidCall (cls : String) (args : List UData) : Py (String × UData) :=
  match args with
  | [d] => do return (cls, ← uidInit d)
  | _ => .error (.typeError "~UID.__init__() takes 2 positional arguments")

/-- `a == b` for two `data` objects: exact comparison of ints and bools (`long_richcompare`,
`bool` is an `int`), else the objects' own `==`. -/
def UData.eqOp (E : UEnv) : UData → UData → Py UData
  | a, b =>
    match a.intVal, b.intVal with
    | some x, some y => .ok (.bool (x == y))
    | _, _ => E.eq a b

/-- The `other` argument of `__eq__`: a `UID` (or subclass) with its `data`, or anything else. -/
inductive UOther where
  | uid (data : UData)
  | notUid
  deriving Repr, DecidableEq

/-- `UID.__eq__(self, other)`, :99-102: `none` is `NotImplemented`. -/
def uidEqM (E : UEnv) (data : UData) (other : UOther) : Py (Option UData) :=
  match other with
  | .notUid => .ok none
  | .uid d => do return some (← data.eqOp E d)

/-- `_PyHASH_MODULUS`, Include/cpython/pyhash.h (`2**61 - 1` on 64-bit builds). -/
def hashModulus : Nat := 2 ^ 61 - 1

/-- `hash(v)` for an `int`, `long_hash`, Objects/longobject.c: `|v| mod (2**61 - 1)` with the
sign of `v`, and `-1` replaced by `-2`. -/
def hashInt (v : Int) : Int :=
  let h : Int := if 0 ≤ v then ((v.toNat % hashModulus : Nat) : Int) else -(((-v).toNat % hashModulus : Nat) : Int)
  if h = -1 then -2 else h

/-- `hash(data)`. -/
def UData.hash (E : UEnv) : UData → Py Int
  | .int v => .ok (hashInt v)
  | .bool b => .ok (if b then 1 else 0)
  | .obj o => E.hash o

/-- `UID.__hash__(self)`, :104-105. -/
def uidHash (E : UEnv) (data : UData) : Py Int := data.hash E

/-! ## `_encode_base64`, `_decode_base64`, :124-132 -/

/-- `_encode_base64(s, maxlinelength)`, :124-125: `binascii.b2a_base64(s, wrapcol=maxlinelength,
newline=False)` (`Binascii.b2aB64`, the 3.15.2 C encoder with its other options at their
defaults: padded, standard alphabet). -/
def encodeBase64 (s : Binascii.Data) (maxlinelength : Int) : Py (List Nat) :=
  Binascii.b2aB64 s true maxlinelength false none

/-- `_decode_base64(s)`, :127-132: a `str` is encoded to UTF-8 (strict) first; then
`binascii.a2b_base64` with every option at its default (`Binascii.a2bB64`: `strict_mode` absent,
padded, standard alphabet, no `ignorechars`, not canonical). -/
def decodeBase64 (s : Binascii.Data) : Py (List Nat) :=
  match s with
  | .str cps => do
    let b ← UnicodeObj.utf8Encode cps .strict
    Binascii.a2bB64 (.bytes b) none true .absent none false
  | _ => Binascii.a2bB64 s none true .absent none false

/-! ## `_escape`, :181-191 -/

/-- `_controlCharPat`, :120-122: the C0 controls except `\t`, `\n` and `\r`. -/
def isCtl (c : Nat) : Bool := c < 32 && c != 9 && c != 10 && c != 13

/-- `str.replace(old, new)` (no count), Objects/unicodeobject.c `replace`: every non-overlapping
occurrence of a non-empty `old`, from the left. -/
def replaceAll (old new : List Nat) : (fuel : Nat) → List Nat → List Nat
  | 0, s => s
  | _ + 1, [] => []
  | f + 1, c :: cs =>
    if old ≠ [] ∧ old.isPrefixOf (c :: cs) then new ++ replaceAll old new f ((c :: cs).drop old.length)
    else c :: replaceAll old new f cs

def strReplace (old new s : List Nat) : List Nat := replaceAll old new (s.length + 1) s

def asc (s : String) : List Nat := s.toList.map Char.toNat

/-- `_escape(text)`, :181-191. -/
def escape (text : List Nat) : Py (List Nat) :=
  if text.any isCtl then
    .error (.valueError "strings can't contain control characters; use bytes instead")
  else
    let text := strReplace [13, 10] [10] text
    let text := strReplace [13] [10] text
    let text := strReplace [38] (asc "&amp;") text
    let text := strReplace [60] (asc "&lt;") text
    let text := strReplace [62] (asc "&gt;") text
    .ok text

/-! ## Dates, :134-160 -/

def isDigitB (c : Nat) : Bool := 48 ≤ c && c ≤ 57

/-- `\d\d` with `re.ASCII` at the start: its `int()` and the rest. -/
def two : List Nat → Option (Nat × List Nat)
  | a :: b :: r => if isDigitB a && isDigitB b then some ((a - 48) * 10 + (b - 48), r) else none
  | _ => none

/-- `\d\d\d\d` at the start. -/
def four : List Nat → Option (Nat × List Nat)
  | a :: b :: c :: d :: r =>
    if isDigitB a && isDigitB b && isDigitB c && isDigitB d then
      some ((a - 48) * 1000 + (b - 48) * 100 + (c - 48) * 10 + (d - 48), r)
    else none
  | _ => none

/-- The separators before month, day, hour, minute and second. -/
def dateSeps : List Nat := [45, 45, 84, 58, 58]

/-- The nested optional groups `(?:-(\d\d)(?:-(\d\d)(?:T(\d\d)(?::(\d\d)(?::(\d\d))?)?)?)?)?`,
taken greedily. -/
def dateGroups : List Nat → List Nat → List Nat × List Nat
  | [], r => ([], r)
  | sep :: seps, r =>
    match r with
    | c :: r' =>
      if c = sep then
        match two r' with
        | some (v, r'') => let (vs, r3) := dateGroups seps r''; (v :: vs, r3)
        | none => ([], r)
      else ([], r)
    | [] => ([], r)

/-- `_dateParser.match(s)`, :137: the groups that matched, in order, and what follows the `Z`.
The groups are nested and optional and each starts with `-`, `T` or `:`, so when the greedy
choice is not followed by `Z` no shorter choice is either (it would need `Z` where a separator
stands): the match is the greedy one or none. -/
def dateMatch (s : List Nat) : Option (List Nat × List Nat) :=
  match four s with
  | none => none
  | some (y, r) =>
    let (fields, r) := dateGroups dateSeps r
    match r with
    | 90 :: rest => some (y :: fields, rest)
    | _ => none

/-- `None.groupdict()`. -/
def noGroupdict : PyExc := .named "AttributeError" "'NoneType' object has no attribute 'groupdict'"

def usPerDay : Int := 86400000000

/-- A datetime's microseconds after 2001-01-01 00:00 from its fields. -/
def fieldsUs (y m d h mi s : Int) : Int :=
  ((Datetime.ymd2ord y m d - epochOrdinal) * 86400 + h * 3600 + mi * 60 + s) * 1000000

/-- `datetime.datetime(*lst)` / `datetime.datetime(*lst, tzinfo=datetime.UTC)` for 1 to 6 ints:
the clinic's missing-argument `TypeError` (clinic/_datetimemodule.c.h), then `new_datetime_ex2`,
Modules/_datetimemodule.c:1210-1240: `check_date_args` (:659-680), `check_time_args`
(:686-711) with microsecond 0 and fold 0; `datetime.UTC` passes the tzinfo check. -/
def datetimeOf (lst : List Nat) (aware : Bool) : Py Obj :=
  match lst with
  | [] => .error .modelFuel
  | [_] => .error (.typeError "datetime() missing required argument 'month' (pos 2)")
  | [_, _] => .error (.typeError "datetime() missing required argument 'day' (pos 3)")
  | y :: m :: d :: rest => do
    Datetime.checkDateArgsC y m d
    let h : Nat := rest.getD 0 0
    let mi : Nat := rest.getD 1 0
    let s : Nat := rest.getD 2 0
    Datetime.checkTimeArgsC h mi s 0 0
    return .date (fieldsUs y m d h mi s) aware

/-- `_date_from_string(s, aware_datetime)`, :140-151, for a `str` `s` (code points): the groups
up to the first that did not match, each through `int()`, then the constructor. -/
def dateFromString (s : List Nat) (aware : Bool) : Py Obj :=
  match dateMatch s with
  | none => .error noGroupdict
  | some (lst, _) => datetimeOf lst aware

/-- `'%04d'` and `'%02d'` of a field in range (a datetime's fields always are: year 1..9999, the
others below 100), as ASCII digits. -/
def pad4 (n : Nat) : List Nat := [48 + n / 1000, 48 + n / 100 % 10, 48 + n / 10 % 10, 48 + n % 10]
def pad2 (n : Nat) : List Nat := [48 + n / 10, 48 + n % 10]

/-- The text of the fields `year[-month[-day[Thour[:minute[:second]]]]]` (without the `Z`). -/
def renderFields : List Nat → List Nat
  | [] => []
  | y :: rest => pad4 y ++ (List.zipWith (fun sep v => sep :: pad2 v) dateSeps rest).flatten

/-- The fields year..second of the wall time `us` microseconds after 2001-01-01 00:00
(`datetime`'s fields: the ordinal through `_ord2ymd`, the time of day). -/
def wallFields (us : Int) : List Nat :=
  let days := us / usPerDay
  let secs := us % usPerDay / 1000000
  let (y, m, d) := Datetime.ord2ymd (epochOrdinal + days)
  [y.toNat, m.toNat, d.toNat, (secs / 3600).toNat, (secs % 3600 / 60).toNat, (secs % 60).toNat]

/-- `d.astimezone(datetime.UTC)` as microseconds after 2001-01-01 00:00 UTC, for a datetime
whose wall time is `us` and whose fixed `utcoffset()` is `off` (`none`: naive, converted from
local time by `localToUtc`), `datetime_astimezone`, Modules/_datetimemodule.c: a zero offset is
UTC already; otherwise `self - offset` (`add_datetime_timedelta`, `OverflowError` out of range). -/
def toUtc (localToUtc : Int → Py Int) (us : Int) (off : Option Int) : Py Int :=
  match off with
  | none => localToUtc us
  | some o =>
    if o = 0 then .ok us
    else
      let u := us - o
      if u < dtMinUs ∨ u > dtMaxUs then .error (.overflowError "date value out of range")
      else .ok u

/-- `_date_to_string(d, aware_datetime)`, :154-160, for a `datetime` `d` (wall time `us`,
offset `off`): the text written, without microseconds. -/
def dateToString (localToUtc : Int → Py Int) (us : Int) (off : Option Int) (aware : Bool) :
    Py (List Nat) := do
  let us ← if aware then toUtc localToUtc us off else pure us
  return renderFields (wallFields us) ++ [90]

end PyLean.TextLibs.Plist
