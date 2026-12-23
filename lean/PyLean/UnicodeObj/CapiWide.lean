import PyLean.UnicodeObj.CapiHelpers
import PyLean.UnicodeObj.CodecUtf8FillThm

/-!
The `wchar_t` and UTF-8 export functions of the `str` C API in Objects/unicodeobject.c (CPython
3.15.2): `unicode_write_widechar` (:1858-1910), `PyUnicode_FromWideChar` (:1913-1969),
`unicode_get_widechar_size` (:3219-3240), `unicode_copy_as_widechar` (:3242-3285),
`PyUnicode_AsWideChar` (:3297-3337), `PyUnicode_AsWideCharString` (:3339-3383),
`_PyUnicode_WideCharString_Converter` (:3387-3407), `_PyUnicode_WideCharString_Opt_Converter`
(:3409-3433), `unicode_ensure_utf8` (:4149-4161), `PyUnicode_AsUTF8AndSize` (:4163-4185),
`PyUnicode_AsUTF8` (:4187-4191), `_PyUnicode_AsUTF8NoNUL` (:4193-4203) and `encode_wstr_utf8`
(:14806-14820).

Scope limits. `wchar_t` is a signed 32-bit integer (`SIZEOF_WCHAR_T == 4`, Linux and macOS): the
`SIZEOF_WCHAR_T == 2` branches (surrogate pairs, Windows) and `HAVE_NON_UNICODE_WCHAR_T_REPRESENTATION`
(Solaris) are not compiled there. A `wchar_t` unit is modelled by its `(Py_UCS4)` value, the same 32
bits read unsigned (so the `wchar_t` -1 is 0xFFFFFFFF), which is what `find_maxchar_surrogates`
and the copies compare and store. A `str` is an exact or subclass instance whose kind is canonical,
as every `str` Python code can make. `PyMem_Malloc` succeeds or fails as the oracle `mallocOk` says.
A caller's buffer is the list of units it holds; reading or writing past it is undefined behaviour,
which the theorems exclude by the documented preconditions (a buffer of `size` units).
-/

namespace PyLean.UnicodeObj.CapiWide

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CapiNew

/-! ## `PyUnicode_FromWideChar` -/

/-- `unicode_write_widechar(kind, data, u, size, 0)`, :1858-1910, for a four-byte `wchar_t`:
`_PyUnicode_CONVERT_BYTES` to `unsigned char` (:1864-1866) or `Py_UCS2` (:1868-1874), each unit
reduced modulo the width of the target (the macro is Include/internal/pycore_unicodeobject.h:43-60),
or the `memcpy` of :1901-1904. -/
def writeWidechar (k : Kind) (u : Str) : Str :=
  match k with
  | .ascii | .ucs1 => u.map (· % 256)                                   -- :1864-1866
  | .ucs2 => u.map (· % 65536)                                          -- :1868-1874 (#else)
  | .ucs4 => u                                                          -- :1876-1906 (#else, :1901-1904)

/-- The units `PyUnicode_FromWideChar` reads: `wcslen` of the buffer for size -1 (:1925-1927),
else the first `size` units (none for a negative size: `find_maxchar_surrogates` walks
`begin < end`). -/
def wideUnits (buf : Str) (size : Int) : Str :=
  if size = -1 then buf.takeWhile (· ≠ 0) else buf.take size.toNat

/-- `PyUnicode_FromWideChar` once `size` is known (`n`), :1932-1968: `buf` is what `u` points at,
`t` the units read. -/
def fromWideAfterSize (buf : Str) (n : Int) (t : Str) (mallocOk : Bool) : Py (Str × Kind) :=
  if n = 0 then .ok ([], .ascii)                                        -- :1933-1934
  else if n = 1 ∧ buf.getD 0 0 < 256 then                               -- :1952-1953
    .ok ((getLatin1Char (buf.getD 0 0)).obj.2, (getLatin1Char (buf.getD 0 0)).obj.1)
  else
    match findMaxcharSurrogates t 0 with                                -- :1957-1959
    | .error e => .error e
    | .ok maxchar =>
      match pyNew n maxchar mallocOk with                               -- :1961-1963
      | .error e => .error e
      | .ok .empty => .ok ([], .ascii)
      | .ok (.alloc k _) => .ok (writeWidechar k t, k)                  -- :1965-1968

/-- `PyUnicode_FromWideChar(u, size)`, :1913-1969. `u` is `NULL` or the units it points at. The
result is the string's units and kind (`unicode_result`, :718-746, returns the object it is given
for a string of two or more characters or of one character of a wide kind, which is all this
path creates). -/
def fromWideChar (u : Option Str) (size : Int) (mallocOk : Bool) : Py (Str × Kind) :=
  if u.isNone ∧ size ≠ 0 then .error (badCallAt 1921)                   -- :1920-1923
  else
    let buf := u.getD []
    let n : Int := if size = -1 then (buf.takeWhile (· ≠ 0)).length else size  -- :1925-1927
    fromWideAfterSize buf n (wideUnits buf size) mallocOk

/-! ## `wchar_t` export -/

/-- `unicode_get_widechar_size(unicode)`, :3219-3240: the length, for a four-byte `wchar_t` (the
count of non-BMP characters, :3228-3237, is the `SIZEOF_WCHAR_T == 2` branch). -/
def getWidecharSize (o : UObj) : Nat := o.units.length

/-- `PyUnicode_DATA` with its NUL: every string keeps one after its characters. -/
def dataOf (o : UObj) : Str := o.units ++ [0]

/-- `unicode_copy_as_widechar(unicode, w, size)`, :3242-3285, into the caller's buffer `w`, for a
four-byte `wchar_t`: the `memcpy` of a UCS-4 string (:3248-3251), or the loops widening a one- or
two-byte string (:3253-3258, :3259-3266), each over `size` units of the data. A negative `size`
is undefined behaviour (`memcpy` of `size * 4` bytes, or a loop `for (; size--; )` that never ends
before running off the buffer), and so is a `size` larger than the buffer: `none`. -/
def copyAsWidechar (o : UObj) (w : List Nat) (size : Int) : Option (List Nat) :=
  if size < 0 ∨ size > w.length then none
  else if o.kind.width = 4 then                                         -- :3248-3251
    some ((dataOf o).take size.toNat ++ w.drop size.toNat)
  else if o.kind = .ascii ∨ o.kind = .ucs1 then                         -- :3253-3258
    some ((dataOf o).take size.toNat ++ w.drop size.toNat)
  else                                                                  -- :3259-3266
    some ((dataOf o).take size.toNat ++ w.drop size.toNat)

/-- What `PyUnicode_AsWideChar` returns and what the caller's buffer holds afterwards. -/
structure AwOut where
  r : Py Int
  buf : List Nat
  deriving Repr, DecidableEq

/-- `PyUnicode_AsWideChar(unicode, w, size)`, :3297-3337. `a` is `NULL` (`none`), a `str` or
another object; `w` is `NULL` or the caller's buffer. `none` is undefined behaviour (a negative
`size` with a buffer). -/
def asWideChar (a : Option CArg) (w : Option (List Nat)) (size : Int) : Option AwOut :=
  match a with
  | none => some ⟨.error (badCallAt 3305), w.getD []⟩                    -- :3304-3307
  | some (.other _) => some ⟨.error badArgument, w.getD []⟩              -- :3308-3311
  | some (.str o) =>
    let res : Int := getWidecharSize o                                  -- :3313
    match w with
    | none => some ⟨.ok (res + 1), []⟩                                   -- :3314-3316
    | some b =>
      let (size', res') := if size > res then (res + 1, res) else (size, size)  -- :3318-3323
      match copyAsWidechar o b size' with                               -- :3324
      | none => none
      | some b' => some ⟨.ok res', b'⟩                                   -- :3336

/-- `PyUnicode_AsWideCharString(unicode, size)`, :3339-3383. `psize` is whether `size` is not
`NULL`. The result is the new buffer (with its NUL) and what `*size` was set to. -/
def asWideCharString (a : Option CArg) (psize : Bool) (mallocOk : Bool) :
    Py (List Nat × Option Nat) :=
  match a with
  | none => .error (badCallAt 3347)                                     -- :3346-3349
  | some (.other _) => .error badArgument                               -- :3350-3353
  | some (.str o) =>
    let buflen := getWidecharSize o                                     -- :3355
    -- PyMem_New(wchar_t, buflen + 1): NULL above PY_SSIZE_T_MAX / sizeof(wchar_t), :3356-3360
    if ((buflen + 1 : Nat) : Int) > ssizeMax / 4 ∨ mallocOk = false then .error memoryError
    else
      match copyAsWidechar o (List.replicate (buflen + 1) 0) (buflen + 1) with  -- :3361
      | none => .error memoryError
      | some buffer =>
        if psize then .ok (buffer, some buflen)                         -- :3373-3375
        else if (buffer.takeWhile (· ≠ 0)).length ≠ buflen then         -- :3376-3381 wcslen
          .error (.valueError "embedded null character")
        else .ok (buffer, none)                                         -- :3382

/-- `*p` after a converter: left alone, set to `NULL`, or set to a new buffer. -/
inductive PSlot where
  | keep
  | null
  | buf (b : List Nat)
  deriving Repr, DecidableEq

/-- What a `PyArg_Parse` converter returns (`ret`), the exception it set, and `*p`. -/
structure CvOut where
  ret : Int
  err : Option PyExc
  p : PSlot
  deriving Repr, DecidableEq

/-- The `obj` of a converter: `NULL` (the cleanup call), `None`, a `str`, or another object with
its `tp_name`. -/
inductive CvArg where
  | null
  | none
  | str (o : UObj)
  | other (tp : String)
  deriving Repr, DecidableEq

/-- `Py_CLEANUP_SUPPORTED`, Include/modsupport.h:57. -/
def cleanupSupported : Int := 0x20000

/-- The `PyUnicode_Check` branch shared by both converters (:3396-3402, :3422-3428). -/
def cvStr (o : UObj) (mallocOk : Bool) : CvOut :=
  match asWideCharString (some (.str o)) false mallocOk with
  | .error e => ⟨0, some e, .null⟩
  | .ok (b, _) => ⟨cleanupSupported, none, .buf b⟩

/-- `_PyUnicode_WideCharString_Converter(obj, ptr)`, :3387-3407. -/
def wcConverter (a : CvArg) (mallocOk : Bool) : CvOut :=
  match a with
  | .null => ⟨1, none, .null⟩                                           -- :3391-3395
  | .str o => cvStr o mallocOk                                          -- :3396-3402
  | .none => ⟨0, some (.typeError s!"argument must be str, not {tpCutS 50 "NoneType"}"), .keep⟩
  | .other tp =>                                                        -- :3403-3406
    ⟨0, some (.typeError s!"argument must be str, not {tpCutS 50 tp}"), .keep⟩

/-- `_PyUnicode_WideCharString_Opt_Converter(obj, ptr)`, :3409-3433. -/
def wcOptConverter (a : CvArg) (mallocOk : Bool) : CvOut :=
  match a with
  | .null => ⟨1, none, .null⟩                                           -- :3413-3417
  | .none => ⟨1, none, .null⟩                                           -- :3418-3421
  | .str o => cvStr o mallocOk                                          -- :3422-3428
  | .other tp =>                                                        -- :3429-3432
    ⟨0, some (.typeError s!"argument must be str or None, not {tpCutS 50 tp}"), .keep⟩

/-! ## UTF-8 export -/

/-- `unicode_ensure_utf8(unicode)`, :4149-4161: `unicode_fill_utf8` only when `PyUnicode_UTF8` is
`NULL` (no cache, :118-127); the new cache state. The critical section and its re-check only
matter in the free-threaded build. -/
def ensureUtf8 (s : Str) (filled : Bool) : Py Unit × Bool :=
  match utf8CacheOf s filled with
  | some _ => (.ok (), filled)
  | none =>
    match unicodeFillUtf8 s with
    | .ok _ => (.ok (), true)
    | .error e => (.error e, false)

/-- What `PyUnicode_AsUTF8AndSize` returns (the bytes before the NUL at the pointer), `*psize`
(none when `psize` is `NULL`), and whether the cache has been filled afterwards. -/
structure U8Out where
  r : Py Bytes
  psize : Option Int
  filled : Bool
  deriving Repr

/-- `PyUnicode_AsUTF8AndSize(unicode, psize)`, :4163-4185. -/
def asUtf8AndSize (a : U8Arg) (psize : Bool) : U8Out :=
  match a with
  | .nonStr => ⟨.error badArgument, if psize then some (-1) else none, false⟩  -- :4166-4172
  | .str s filled =>
    match ensureUtf8 s filled with                                      -- :4174
    | (.error e, f) => ⟨.error e, if psize then some (-1) else none, f⟩  -- :4174-4179
    | (.ok (), f) =>
      let b := (utf8CacheOf s f).getD []
      ⟨.ok b, if psize then some b.length else none, f⟩                 -- :4181-4184

/-- `PyUnicode_AsUTF8(unicode)`, :4187-4191. -/
def asUtf8 (a : U8Arg) : U8Out := asUtf8AndSize a false

/-- `_PyUnicode_AsUTF8NoNUL(unicode)`, :4193-4203: `strlen` of the result against the size. -/
def asUtf8NoNUL (a : U8Arg) : Py Bytes × Bool :=
  let o := asUtf8AndSize a true
  match o.r with
  | .error e => (.error e, o.filled)
  | .ok b =>
    if ((b.takeWhile (· ≠ 0)).length : Int) ≠ o.psize.getD 0 then
      (.error (.valueError "embedded null character"), o.filled)         -- :4198-4201
    else (.ok b, o.filled)

/-! ## `encode_wstr_utf8` -/

/-- `encode_wstr_utf8(wstr, str, name)`, :14806-14820: `_Py_EncodeUTF8Ex(wstr, str, NULL, NULL, 1,
_Py_ERROR_STRICT)` (:5607-5728, `pyEncodeUtf8Ex`); -2 becomes `RuntimeError('cannot encode
<name>')`, any other negative result `MemoryError`. `mallocOk` is whether `PyMem_RawMalloc`
(:5637) and `PyMem_RawRealloc` (:5709) succeed; either failing returns -1 (:5642-5644,
:5714-5725), and the first comes before the loop, so before any encoding error. -/
def encodeWstrUtf8 (wstr : List Nat) (name : String) (mallocOk : Bool) : Py Bytes :=
  match pyEncodeUtf8Ex wstr .strict with                                -- :14810
  | .ok b => if mallocOk then .ok b else .error memoryError
  | .encodingError _ =>
    if mallocOk then .error (.named "RuntimeError" s!"cannot encode {name}")  -- :14811-14814
    else .error memoryError
  | .noMemory | .badHandler => .error memoryError                       -- :14815-14818

end PyLean.UnicodeObj.CapiWide
