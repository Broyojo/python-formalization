import PyLean.TextLibs.UrlModel
import PyLean.UnicodeObj.Repr

/-!
More of `Lib/urllib/parse.py` (CPython 3.15.2): the result methods that 3.15 added to
`_ResultBase` (`__replace__`, `_replace`, `__getstate__`), `_Quoter.__repr__`, and `_to_bytes` and
`unwrap` on arguments of any type.

These are generic where the source is: a field of a result, a keyword value and `_keep_empty`
can be any object, so they are type parameters; `bool(v == False)` on `_keep_empty`, and `repr`
and `str` of arbitrary objects, are fallible oracles.
-/

namespace PyLean.TextLibs.Url

open PyLean

/-! ## `_ResultBase._replace` and `__replace__`, Lib/urllib/parse.py:286-300 -/

/-- A result object with fields of any type: the fields, whether it is one of the `Bytes`
classes, and its `_keep_empty` slot (`none` when unset). -/
structure ResG (α κ : Type) where
  fields : List α
  isBytes : Bool
  keep : Option κ

/-- `field_names` of the three namedtuples, by their length: Lib/urllib/parse.py:320
(`'url fragment'`), :331-332 and :338-339. -/
def resFieldNames : Nat → List String
  | 2 => ["url", "fragment"]
  | 5 => ["scheme", "netloc", "path", "query", "fragment"]
  | 6 => ["scheme", "netloc", "path", "params", "query", "fragment"]
  | _ => []

/-- `kwds.pop(name, default)` on a dict of keyword arguments. -/
def kwPop {α : Type} (kw : List (String × α)) (name : String) (dflt : α) : α × List (String × α) :=
  match kw.find? (·.1 == name) with
  | some (_, v) => (v, kw.filter (·.1 != name))
  | none => (dflt, kw)

/-- `_map(kwds.pop, field_names, self)` consumed by `tuple_new`, Lib/collections/__init__.py:464:
one `pop` per field, in order, stopping at the shorter of the two. -/
def popFields {α : Type} : List String → List α → List (String × α) → List α × List (String × α)
  | n :: ns, x :: xs, kw =>
    let (v, kw) := kwPop kw n x
    let (r, kw) := popFields ns xs kw
    (v :: r, kw)
  | _, _, kw => ([], kw)

/-- The namedtuple `_replace`, Lib/collections/__init__.py:463-467, with `_make` (:454-458). -/
def ntReplace {α : Type} (names : List String) (self : List α) (kw : List (String × α)) :
    Py (List α) :=
  let (result, kw) := popFields names self kw
  if result.length != names.length then
    .error (.typeError s!"Expected {names.length} arguments, got {result.length}")
  else if !kw.isEmpty then .error (.typeError "~Got unexpected field names")
  else .ok result

/-- `_ResultBase._replace`, :294-300: the namedtuple's `_replace` (a new object of the same
class, its `_keep_empty` slot unset), then `result._keep_empty = self._keep_empty`, skipped when
reading `self._keep_empty` raises `AttributeError` (the slot is unset). -/
def resReplace {α κ : Type} (r : ResG α κ) (kw : List (String × α)) : Py (ResG α κ) := do
  let fields ← ntReplace (resFieldNames r.fields.length) r.fields kw
  let result : ResG α κ := { fields, isBytes := r.isBytes, keep := none }
  match r.keep with
  | some k => pure { result with keep := some k }
  | none => pure result

/-- `_ResultBase.__replace__`, :286-292: `super().__replace__` is the namedtuple's `__replace__`,
which is its `_replace` (Lib/collections/__init__.py:504), then the same copy of
`_keep_empty`. -/
def resDunderReplace {α κ : Type} (r : ResG α κ) (kw : List (String × α)) : Py (ResG α κ) := do
  let fields ← ntReplace (resFieldNames r.fields.length) r.fields kw
  let result : ResG α κ := { fields, isBytes := r.isBytes, keep := none }
  match r.keep with
  | some k => pure { result with keep := some k }
  | none => pure result

/-- A `Res` as a `ResG`. -/
def Res.toG (r : Res) : ResG (Option Str) Bool := { fields := r.fields, isBytes := r.isBytes, keep := r.keep }

def ResG.toRes (r : ResG (Option Str) Bool) : Res := { fields := r.fields, isBytes := r.isBytes, keep := r.keep }

/-! ## `_ResultBase.__getstate__`, :308-317 -/

/-- What `object.__getstate__` returns: `None`, or `(None, slots)` where the slot dict holds
`_keep_empty` (`some v`) or is empty (`none`). -/
inductive PState (κ : Type) where
  | none
  | pair (slot : Option κ)
  deriving Repr, DecidableEq

/-- `object.__getstate__` (`object_getstate_default` with `required = 0`,
Objects/typeobject.c:7979-8101) on a result: the classes have no instance dict, so `state` is
`None` (:7991-7992); `_PyType_GetSlotNames` gives `['_keep_empty']`, and the pair `(None, slots)`
is built only when the slot is set (:8030-8094). -/
def objGetstate {κ : Type} (keep : Option κ) : PState κ :=
  match keep with
  | some v => .pair (some v)
  | none => .none

/-- `except LookupError`: `KeyError`, `IndexError` and `LookupError` itself. -/
def isLookupError : PyExc → Bool
  | .keyError _ | .indexError _ => true
  | .named c _ => c == "LookupError"
  | _ => false

/-- `_ResultBase.__getstate__`, :308-317. `eqDefault v` is `bool(v == _MISSING_AS_NONE_DEFAULT)`
(`_MISSING_AS_NONE_DEFAULT` is `False`, :281), which may raise. -/
def resGetstate {κ : Type} (eqDefault : κ → Py Bool) (keep : Option κ) : Py (PState κ) :=
  let state := objGetstate keep
  let body : Py (PState κ) :=
    match state with
    | .none => .error (.typeError "'NoneType' object is not subscriptable")
    | .pair none => .error (.keyError "'_keep_empty'")
    | .pair (some v) =>
      match eqDefault v with
      | .error e => .error e
      | .ok false => .ok state
      | .ok true =>
        -- `del state[1]['_keep_empty']`, then `if state == (None, {}): state = None`
        let state : PState κ := .pair none
        .ok (match state with
          | .pair none => .none
          | s => s)
  match body with
  | .error e => if isLookupError e then .ok state else .error e
  | .ok s => .ok s

/-- `bool(b == False)` for a `bool` `_keep_empty`, as `urlsplit`, `urlparse` and `urldefrag` set
it (`missing_as_none` a `bool`). -/
def boolEqFalse (b : Bool) : Py Bool := .ok (b == false)

/-! ## `_Quoter.__repr__`, :1011-1012 -/

/-- `repr(d)` of a dict with these items in order, `dict_repr` (Objects/dictobject.c:3641-3724):
`'{}'` for no item, else `'{'`, then `repr(key) + ': ' + repr(value)` for each item with `', '`
between them, then `'}'`; a failing `repr` propagates. The dict is the fresh copy `dict(self)`,
so the `Py_ReprEnter` guard never fires. -/
def dictItems {κ ν : Type} (rk : κ → Py Str) (rv : ν → Py Str) : Bool → List (κ × ν) → Py Str
  | _, [] => .ok []
  | first, (k, v) :: r => do
    let sep : Str := if first then [] else [44, 32]
    let a ← rk k
    let b ← rv v
    let t ← dictItems rk rv false r
    pure (sep ++ a ++ [58, 32] ++ b ++ t)

def dictRepr {κ ν : Type} (rk : κ → Py Str) (rv : ν → Py Str) (items : List (κ × ν)) : Py Str :=
  if items.isEmpty then .ok [123, 125]
  else do
    let body ← dictItems rk rv true items
    pure ([123] ++ body ++ [125])

/-- `_Quoter.__repr__`, :1011-1012: `f"<Quoter {dict(self)!r}>"`. `dict(self)` copies the
entries in insertion order (`dict_merge`'s dict fast path, as `_Quoter` keeps `dict.__iter__`). -/
def quoterRepr {κ ν : Type} (rk : κ → Py Str) (rv : ν → Py Str) (items : List (κ × ν)) : Py Str := do
  let d ← dictRepr rk rv items
  pure (cs "<Quoter " ++ d ++ [62])

/-- `self[b]` on a `_Quoter` whose cache is `items`: the cached string, else `__missing__`
(:1014-1018), which stores it at the end. `safe` is the `safe` given to `__init__` (:1009). -/
def quoterGet (safe : Str) (items : List (Nat × Str)) (b : Nat) : Str × List (Nat × Str) :=
  match items.find? (·.1 == b) with
  | some (_, s) => (s, items)
  | none =>
    let res := quoteByte safe b
    (res, items ++ [(b, res)])

/-- The cache after looking up `bs` in order, starting empty. -/
def quoterAfter (safe : Str) (bs : List Nat) : List (Nat × Str) :=
  bs.foldl (fun items b => (quoterGet safe items b).2) []

/-- `repr(int)` of a non-negative int. -/
def natRepr (n : Nat) : Str := cs (toString n)

/-- `repr(str)`. -/
def strRepr (s : Str) : Py Str := .ok (UnicodeObj.unicodeRepr s)

/-! ## `_to_bytes` and `unwrap` on any argument, :1209-1233 -/

/-- An argument: a `str`, or another object. -/
inductive Obj (α : Type) where
  | str (s : Str)
  | other (a : α)
  deriving Repr, DecidableEq

/-- `_to_bytes`, :1209-1220: a `str` goes through `url.encode("ASCII").decode()`, and a
`UnicodeError` from either is replaced by `UnicodeError("URL " + repr(url) + " contains
non-ASCII characters")`; any other object is returned as it is. -/
def toBytesG {α : Type} : Obj α → Py (Obj α)
  | .str s =>
    let attempt : Py Str := do
      let b ← asciiEnc s
      UnicodeObj.utf8Decode b .strict
    match attempt with
    | .ok t => .ok (.str t)
    | .error _ => .error (.named "UnicodeError" "~URL contains non-ASCII characters")
  | .other a => .ok (.other a)

/-- `unwrap`, :1223-1233: `str(url)` (`strOf`, the identity on a `str`), then the `str`
body `unwrap` of `UrlModel`. -/
def unwrapG {α : Type} (strOf : α → Py Str) (url : Obj α) : Py Str := do
  let s ← match url with
    | .str s => pure s
    | .other a => strOf a
  pure (unwrap s)

/-! ## `parse_qsl` and `parse_qs` on any `qs`, :859-981 -/

/-- `warnings.warn(message, category, stacklevel=n)` as a fallible effect, given the category's
name, the message and `stacklevel`: a filter (`-W error`) or a `showwarning` hook can make it
raise, and the frame `stacklevel` names decides which filters match. -/
abbrev WarnFn := String → String → Int → Py Unit

/-- The `qs` argument of `parse_qsl`: `None`, a `str`, `bytes` or `bytearray` (`Arg`), or any
other object, given by its type's `__name__`, its type's `tp_name`, what `bytes(memoryview(qs))`
gives when the type has the buffer protocol (its bytes, or the exception `__buffer__` raises;
`none` when the type has no buffer protocol) and what `bool(qs)` gives (fallible). Exception
classes are modelled by identity, so a subclass of `TypeError` raised by `__buffer__` is out of
scope. -/
inductive QsObj where
  | arg (a : Arg)
  | obj (name tpName : String) (buffer : Option (Py Str)) (truth : Py Bool)
  deriving Repr

/-- `"%.200s"`: at most 200 UTF-8 bytes, an incomplete last character dropped. -/
def truncU8 : Nat → List Char → List Char
  | _, [] => []
  | n, c :: cs => if c.utf8Size ≤ n then c :: truncU8 (n - c.utf8Size) cs else []

/-- `memoryview(qs)` refusing a type without the buffer protocol, Objects/memoryobject.c:821-823. -/
def memoryviewRefusal (tpName : String) : PyExc :=
  .typeError ("memoryview: a bytes-like object is required, not '" ++ String.ofList (truncU8 200 tpName.toList) ++ "'")

/-- The message of the `DeprecationWarning` at :948-950. -/
def qslDeprecMsg (name : String) : String :=
  "Accepting " ++ name ++ " objects with false value in urllib.parse.parse_qsl() is deprecated as of 3.14"

/-- `except TypeError`. -/
def isTypeErr : PyExc → Bool
  | .typeError _ => true
  | _ => false

/-- `if not separator or not isinstance(separator, (str, bytes))` fails, :931. -/
def qslSepOk : Arg → Bool
  | .str s => !s.isEmpty
  | .bytes b false => !b.isEmpty
  | _ => false

/-- `parse_qsl`, :902-981, on any `qs`, with `_stacklevel` (default 1). The separator check
(:931-932) comes first; a `str`, `None`, `bytes` or `bytearray` then goes as `parseQsl` (for
`bytes`/`bytearray` `bytes(memoryview(qs))` is the same bytes). Any other object reaches the
`try` of :942-953: `bytes(memoryview(qs))` (:945); bytes go on as a `bytes` query (:954-981); a
`TypeError` runs the `except` (:946-953): `not qs` (its error propagating), and for a false `qs`
`warnings.warn(f"Accepting {type(qs).__name__} objects with false value in
urllib.parse.parse_qsl() is deprecated as of 3.14", DeprecationWarning,
stacklevel=_stacklevel + 1)` (:948-951; an error from it propagates) and `[]` (:952), and for a
true `qs` the `TypeError` re-raised (:953); any other exception propagates. -/
def parseQslX (warn : WarnFn) (qs : QsObj) (o : QslOpts) (stacklevel : Int := 1) : Py (List (Str × Str)) :=
  match qs with
  | .arg a => parseQsl a o
  | .obj name tpName buffer truth =>
    if !qslSepOk o.sep then .error (.valueError "Separator must be of type string or bytes.")
    else
      let mv : Py Str := match buffer with
        | none => .error (memoryviewRefusal tpName)
        | some r => r
      match mv with
      | .ok b => parseQsl (.bytes b false) o
      | .error e =>
        if isTypeErr e then
          match truth with
          | .error e' => .error e'
          | .ok false => (warn "DeprecationWarning" (qslDeprecMsg name) (stacklevel + 1)).map (fun _ => [])
          | .ok true => .error e
        else .error e

/-- `parse_qs`, :859-899, on any `qs`: `parse_qsl(..., _stacklevel=2)` (:890-893), then the
grouping loop (:894-899). -/
def parseQsX (warn : WarnFn) (qs : QsObj) (o : QslOpts) : Py (List (Str × List Str)) := do
  let pairs ← parseQslX warn qs o 2
  pure (groupPairs pairs [])

end PyLean.TextLibs.Url
