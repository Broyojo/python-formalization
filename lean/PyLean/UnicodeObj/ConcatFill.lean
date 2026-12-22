import PyLean.UnicodeObj.CompareUtf8
import PyLean.UnicodeObj.MethPad

/-!
Concatenation and in-place filling of `str` in Objects/unicodeobject.c (CPython 3.15.2):
`PyUnicode_Concat` (:11359-11405), `PyUnicode_Append` (:11408-11482), `PyUnicode_AppendAndDel`
(:11485-11489), `unicode_check_modifiable` (:1374-1382), `_PyUnicode_IsModifiable`
(:1748-1766), `_PyUnicode_FastFill` (:10212-10222) with `_PyUnicode_Fill`
(Include/internal/pycore_unicodeobject.h:64-94), `PyUnicode_Fill` (:10225-10255), and
`replace_1char_inplace` (:10552-10574) with `STRINGLIB(replace_1char_inplace)`
(Objects/stringlib/replace.h:7-53), with the callees `PyUnicode_FromObject` (:3448-3464),
`_PyUnicode_Copy` (:2435-2455), `unicode_resize` (:1769-1807) and `_PyUnicode_ResizeCompact`
(:1074-1133).

Objects are modelled by identity and type (`CObj` of `CompareApi`); the empty-string singleton
is the object whose identity is `E`. Every exact `str` is compact (3.12+ creates no other).
`PyObject_Malloc`/`PyObject_Realloc` succeed or fail as the oracle `mallocOk` says.

Scope limit: object identity of a string resized in place. `PyUnicode_Append` may grow the left
object where it lies (`PyObject_Realloc` may move it); its only reference is `*p_left`, so no
other holder can tell, and the model returns it as a new string (`.fresh`).
-/

namespace PyLean.UnicodeObj.CatFill

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CmpApi PyLean.UnicodeObj.SrchApi

/-! ## Results and allocation -/

/-- The object a call returns or leaves in `*p_left`: one of its inputs (a new reference to the
very same object), or a new exact `str` holding `s` (for `s = []`, `PyUnicode_New(0, ·)` gives
the empty-string singleton, :1281-1283). -/
inductive CRes where
  | same (o : CObj)
  | fresh (s : Str)

/-- The characters of a result. -/
def CRes.value : CRes → Option Str
  | .same (.str _ _ s) => some s
  | .same (.other ..) => none
  | .fresh s => some s

/-- Whether a result is an exact `str`. -/
def CRes.exact : CRes → Bool
  | .same (.str _ tp _) => tp == "str"
  | .same (.other ..) => false
  | .fresh _ => true

/-- `PyUnicode_New(size, maxchar)`, :1278-1371: its checks (`pyUnicodeNew`), then
`PyObject_Malloc` (:1332-1335) for a non-empty string. -/
def newObj (size : Nat) (maxchar : Nat) (mallocOk : Bool) : Py Unit := do
  pyUnicodeNew size maxchar
  if size ≠ 0 ∧ !mallocOk then throw memoryError

/-- `%.200s` of a type name. -/
def tp200 (n : String) : String := String.ofList (truncUtf8 200 n.toList)

/-- `PyErr_BadInternalCall()` at `line` of Objects/unicodeobject.c. -/
def badCall (line : Nat) : PyExc :=
  .named "SystemError" s!"Objects/unicodeobject.c:{line}: bad argument to internal function"

/-! ## `PyUnicode_Concat` -/

/-- `_PyUnicode_Copy(unicode)`, :2435-2455, for a `str` (the only callers here pass one):
`PyUnicode_New(length, PyUnicode_MAX_CHAR_VALUE(unicode))`, then the units copied. -/
def unicodeCopy (s : Str) (mallocOk : Bool) : Py CRes := do
  newObj s.length (maxCharValue s) mallocOk
  return .fresh s

/-- `PyUnicode_FromObject(obj)`, :3448-3464: an exact `str` itself, a `str` subclass instance
copied, anything else a `TypeError`. -/
def fromObject (o : CObj) (mallocOk : Bool) : Py CRes :=
  match o with
  | .str _ tp s => if tp = "str" then .ok (.same o) else unicodeCopy s mallocOk
  | .other _ tp _ =>
    .error (.typeError s!"Can't convert '{tp100 tp}' object to str implicitly")

/-- `ensure_unicode(obj)` = `_PyUnicode_EnsureUnicode`, Include/internal/pycore_unicodeobject.h:96-105
(`%T`: the fully qualified type name). -/
def ensureUnicodeC : CObj → Py Str
  | .str _ _ s => .ok s
  | .other _ _ fq => .error (.typeError s!"must be str, not {fq}")

/-- `PyUnicode_Concat(left, right)`, :11359-11405. -/
def concat (left right : CObj) (E : Nat) (mallocOk : Bool) : Py CRes := do
  let ls ← ensureUnicodeC left                                         -- :11365-11366
  let rs ← match right with                                            -- :11368-11373
    | .str _ _ s => pure s
    | .other _ tp _ =>
      throw (.typeError s!"can only concatenate str (not \"{tp200 tp}\") to str")
  if left.id = E then return ← fromObject right mallocOk               -- :11377-11379
  if right.id = E then return ← fromObject left mallocOk               -- :11380-11382
  if (ls.length : Int) > ssizeMax - rs.length then                     -- :11386-11390
    throw (.overflowError "strings are too large to concat")
  let maxchar := max (maxCharValue ls) (maxCharValue rs)               -- :11393-11395
  newObj (ls.length + rs.length) maxchar mallocOk                      -- :11398-11400
  return .fresh (ls ++ rs)                                             -- :11401-11404

/-! ## `_PyUnicode_IsModifiable`, `unicode_check_modifiable` -/

/-- The state `_PyUnicode_IsModifiable` reads besides the type: `Py_REFCNT` (unique means 1 in
the default build, Include/internal/pycore_object.h:184-187), the cached hash (`-1`: not
computed) and the interned state. -/
structure SFlags where
  refcnt : Nat
  hash : Int
  interned : Bool

/-- `_PyUnicode_IsModifiable(unicode)`, :1748-1766, in its order. `unicode` is a `str`
(asserted). -/
def isModifiable (o : CObj) (f : SFlags) : Bool :=
  match o with
  | .str _ tp _ =>
    if tp ≠ "str" then false                  -- :1751-1752 PyUnicode_CheckExact
    else if f.refcnt ≠ 1 then false           -- :1755-1756 _PyObject_IsUniquelyReferenced
    else if f.hash ≠ -1 then false            -- :1757-1758
    else if f.interned then false             -- :1759-1760
    else true
  | .other .. => false

/-- `unicode_check_modifiable(unicode)`, :1374-1382. -/
def checkModifiable (o : CObj) (f : SFlags) : Py Unit :=
  if !isModifiable o f then .error (.named "SystemError" "Cannot modify a string currently used")
  else .ok ()

/-! ## `PyUnicode_Append`, `PyUnicode_AppendAndDel` -/

/-- After `PyUnicode_Append`: `*p_left` (`none`: NULL; also `none` when `p_left` itself is NULL,
there being no slot) and the error indicator. -/
structure AOut where
  left : Option CRes
  err : Option PyExc

/-- `goto error` (:11480-11481): `Py_CLEAR(*p_left)` with `e` set. -/
def aFail (e : PyExc) : AOut := ⟨none, some e⟩

/-- `unicode_resize(p_left, length)` (:1769-1807) with the compact branch
`_PyUnicode_ResizeCompact` (:1074-1133), for the exact (so compact) `str` `left` holding `ls`,
followed by the copy of `rs` into the new area (:11454-11455); `none` is a failure with
`MemoryError` set. -/
def resizeAppend (left : CObj) (f : SFlags) (ls rs : Str) (E : Nat) (mallocOk : Bool) :
    Option CRes :=
  let length := ls.length + rs.length
  if ls.length = length then some (.same left)                         -- :1782-1783
  else if length = 0 then some (.same (.str E "str" []))               -- :1785-1789
  else if !isModifiable left f then                                    -- :1791-1797 resize_copy
    match newObj length (maxCharValue ls) mallocOk with
    | .ok _ => some (.fresh (ls ++ rs))
    | .error _ => none
  else
    -- _PyUnicode_ResizeCompact: :1084 is the same check, true here; :1100-1103 the size limit
    -- for this kind (`newSizes (maxCharValue ls)` is `char_size`, `struct_size` of `ls`'s
    -- kind); :1116-1121 PyObject_Realloc.
    match pyUnicodeNew length (maxCharValue ls) with
    | .error _ => none
    | .ok _ => if !mallocOk then none else some (.fresh (ls ++ rs))

/-- Whether `PyUnicode_Append` takes the in-place branch, :11447-11454. -/
def inPlace (left : CObj) (f : SFlags) (rtp : String) (ls rs : Str) : Bool :=
  isModifiable left f && rtp == "str" && decide (kindWidth rs ≤ kindWidth ls) &&
    !(isAsciiS ls && !isAsciiS rs)

/-- `PyUnicode_Append(p_left, right)`, :11408-11482. `pLeft = none`: `p_left` is NULL;
`some none`: `*p_left` is NULL. `pending`: the error already set (`PyErr_Occurred()`). `f`: the
state of `*p_left`. -/
def append (pLeft : Option (Option CObj)) (right : Option CObj) (pending : Option PyExc)
    (f : SFlags) (E : Nat) (mallocOk : Bool) : AOut :=
  match pLeft with
  | none => ⟨none, some (pending.getD (badCall 11416))⟩                -- :11414-11418
  | some left =>
    match left, right with
    | some l@(.str li _ ls), some r@(.str ri rtp rs) =>
      if li = E then ⟨some (.same r), pending⟩                          -- :11429-11433
      else if ri = E then ⟨some (.same l), pending⟩                     -- :11434-11436
      else if (ls.length : Int) > ssizeMax - rs.length then             -- :11440-11444
        aFail (.overflowError "strings are too large to concat")
      else if inPlace l f rtp ls rs then                             -- :11447-11462
        match resizeAppend l f ls rs E mallocOk with
        | some res => ⟨some res, pending⟩
        | none => aFail memoryError
      else                                                              -- :11463-11476
        let maxchar := max (maxCharValue ls) (maxCharValue rs)
        match newObj (ls.length + rs.length) maxchar mallocOk with
        | .ok _ => ⟨some (.fresh (ls ++ rs)), pending⟩
        | .error e => aFail e
    | _, _ => ⟨none, some (pending.getD (badCall 11423))⟩               -- :11420-11425

/-- `PyUnicode_AppendAndDel(pleft, right)`, :11485-11489: `PyUnicode_Append`, then
`Py_XDECREF(right)`; the second component is whether a reference to `right` was released. -/
def appendAndDel (pLeft : Option (Option CObj)) (right : Option CObj) (pending : Option PyExc)
    (f : SFlags) (E : Nat) (mallocOk : Bool) : AOut × Bool :=
  let out := append pLeft right pending f E mallocOk
  (out, right.isSome)

/-! ## Filling -/

/-- A string object being filled: its kind (`PyUnicode_KIND`, with the ASCII flag), its units,
whether it is an exact `str`, and the state `_PyUnicode_IsModifiable` reads. The kind is the one
the object was created with, which need not be the canonical kind of its current units. -/
structure FStr where
  id : Nat
  tp : String
  kind : Kind
  units : List Nat
  flags : SFlags

def FStr.obj (u : FStr) : CObj := .str u.id u.tp u.units

/-- `_PyUnicode_Fill(kind, data, value, start, length)`,
Include/internal/pycore_unicodeobject.h:64-94: the 1-byte kind `memset`s `(size_t)length`
copies of `(unsigned char)value`, the 2- and 4-byte kinds loop `to < end` with the value cast to
the unit type. `n` is the number of units written; `none`: a write outside the string's buffer
(`length` negative for `memset`, or `start + length` past the end). -/
def cFill (k : Kind) (units : List Nat) (value start : Nat) (length : Int) : Option (List Nat) :=
  let n : Nat := if k.width = 1 then (length % 2 ^ 64).toNat else length.toNat
  let v := value % 2 ^ (8 * k.width)
  if n = 0 then some units
  else if start + n > units.length then none
  else some (units.mapIdx fun i x => if start ≤ i ∧ i < start + n then v else x)

/-- `_PyUnicode_FastFill(unicode, start, length, fill_char)`, :10212-10222. -/
def fastFill (u : FStr) (start : Nat) (length : Int) (fill : Nat) : Option (List Nat) :=
  cFill u.kind u.units fill start length

/-- The object `PyUnicode_Fill` is given. -/
inductive FArg where
  | str (u : FStr)
  | other (tp : String)

/-- `PyUnicode_Fill(unicode, start, length, fill_char)`, :10225-10255: the number written and
the units afterwards. `none`: a write outside the buffer (never, see `FillExact`). -/
def pyUnicodeFill (o : FArg) (start length : Int) (fill : Nat) : Py (Option (Int × List Nat)) :=
  match o with
  | .other _ => .error (badCall 10231)                                 -- :10230-10233
  | .str u => do
    checkModifiable u.obj u.flags                                      -- :10234-10235
    if start < 0 then throw (.indexError "string index out of range")  -- :10237-10240
    if fill > u.kind.maxChar then                                      -- :10241-10246
      throw (.valueError "fill character is bigger than the string maximum character")
    let maxlen : Int := u.units.length - start                         -- :10248
    let length := min maxlen length                                    -- :10249
    if length ≤ 0 then return some (0, u.units)                        -- :10250-10251
    return (fastFill u start.toNat length fill).map fun r => (length, r)  -- :10253-10254

/-! ## `replace_1char_inplace` -/

/-- `STRINGLIB_FAST_MEMCHR` (`memchr`, `wmemchr`) or `FASTSEARCH(s, end - s, &ch1, 1, 0,
FAST_SEARCH)` on `[t, end)`: the first index from `t` holding `c`. -/
def firstFrom (d : List Nat) (c t : Nat) : Option Nat :=
  ((d.drop t).findIdx? (· = c)).map (· + t)

/-- The search loop of replace.h:21-48, entered with `*s != u1` at `s` and `attempts` left
(10 at :22): `none` is a `return`, `some s'` the next position to write. `w` is the unit width;
the fallback searches for `u1` cast to the unit type (`(unsigned char)u1` for `memchr`,
`(STRINGLIB_CHAR)u1` at :39). -/
def r1Scan (w : Nat) (d : List Nat) (u1 : Nat) : Nat → Nat → Option Nat
  | attempts, s =>
    let s := s + 1                                                     -- :25
    if s = d.length then none                                          -- :25-26
    else if d.getD s 0 = u1 then some s                                -- :27-28
    else match attempts with
      | 0 | 1 =>                                                       -- :29 (`!--attempts`)
        firstFrom d (u1 % 2 ^ (8 * w)) (s + 1)                         -- :33-44
      | a + 2 => r1Scan w d u1 (a + 1) s

/-- The outer loop of replace.h:12-52 from a position `s` just written; `maxcount` is the value
before the `--maxcount` of :12. -/
def r1Loop (w : Nat) (u1 u2 : Nat) : Nat → List Nat → Nat → Int → List Nat
  | 0, d, _, _ => d
  | fuel + 1, d, s, maxcount =>
    let maxcount := maxcount - 1
    if maxcount = 0 then d                                             -- :12 `--maxcount`
    else
      let s := s + 1
      if s = d.length then d                                           -- :12 `++s != end`
      else
        let next := if d.getD s 0 ≠ u1 then r1Scan w d u1 10 s else some s   -- :21-49
        match next with
        | none => d
        | some s' => r1Loop w u1 u2 fuel (d.set s' (u2 % 2 ^ (8 * w))) s' maxcount  -- :51

/-- `STRINGLIB(replace_1char_inplace)(data + pos, data + len, u1, u2, maxcount)`,
replace.h:7-53: `*s = u2`, then the loop. -/
def r1Inplace (w : Nat) (d : List Nat) (pos u1 u2 : Nat) (maxcount : Int) : List Nat :=
  r1Loop w u1 u2 d.length (d.set pos (u2 % 2 ^ (8 * w))) pos maxcount

/-- `replace_1char_inplace(u, pos, u1, u2, maxcount)`, :10552-10574: dispatch on the kind of
`u` to the `ucs1lib`, `ucs2lib`, `ucs4lib` instantiation. -/
def replace1charInplace (k : Kind) (d : List Nat) (pos u1 u2 : Nat) (maxcount : Int) :
    List Nat :=
  if k.width = 1 then r1Inplace 1 d pos u1 u2 maxcount                 -- :10558-10562
  else if k.width = 2 then r1Inplace 2 d pos u1 u2 maxcount            -- :10563-10567
  else r1Inplace 4 d pos u1 u2 maxcount                                -- :10568-10573

end PyLean.UnicodeObj.CatFill
