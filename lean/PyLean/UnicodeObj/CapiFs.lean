import PyLean.UnicodeObj.CodecUtf8EncThm
import PyLean.UnicodeObj.ObjectUtf8Writer
import PyLean.UnicodeObj.MethPad

/-!
The filesystem encoding functions of the `str` C API, Objects/unicodeobject.c, CPython 3.15.2:
`PyUnicode_EncodeFSDefault` (:3793-3825), `PyUnicode_DecodeFSDefault` (:4019-4023),
`PyUnicode_DecodeFSDefaultAndSize` (:4025-4058), `PyUnicode_FSConverter` (:4061-4098) and
`PyUnicode_FSDecoder` (:4101-4143), with `PyOS_FSPath` (Modules/posixmodule.c:17370-17406), which
the two converters call.

**Scope: the UTF-8 filesystem codec.** The encode and decode functions branch on
`interp->unicode.fs_codec` (:3796-3798, :4028-4030). Once `_PyUnicode_InitEncodings` has run and
the filesystem encoding is UTF-8, `fs_codec->utf8` is set (`init_fs_codec`, :14883-14937) and they
are `unicode_encode_utf8` / `unicode_decode_utf8` with the codec's error handler (:3798-3802,
:4030-4035), both modelled already (CodecUtf8Enc.lean, ObjectUtf8.lean). That is the configuration
of every POSIX interpreter in UTF-8 mode or under a UTF-8 locale, and of every interpreter built with
`_Py_FORCE_UTF8_FS_ENCODING` (macOS, Android, VxWorks, WASI); the error handler is
`surrogateescape` there unless `PyConfig.filesystem_errors` says otherwise (Doc/c-api/init_config.rst:1437-1452:
"On other platforms: use "surrogateescape" by default"). The difftest platform runs UTF-8 mode with
`surrogateescape` (`sys.getfilesystemencoding()` 'utf-8', `sys.getfilesystemencodeerrors()`
'surrogateescape'). Two branches are out of scope because what they compute is the C library's
locale: `fs_codec->encoding` set and not UTF-8 (a non-UTF-8 locale codec by name, :3803-3808,
:4036-4042) and the branch before `_PyUnicode_InitEncodings` (`wcstombs`/`mbstowcs` through
`unicode_encode_locale`/`unicode_decode_locale`, :3809-3824, :4043-4057).

The error handler of the codec is a parameter `h` (`fs_codec->error_handler`, and `errors` its
name); the properties are stated for `surrogateescape`.
-/

namespace PyLean.UnicodeObj.CapiFs

open PyLean PyLean.UnicodeObj

/-! ## Encode and decode -/

/-- `PyUnicode_EncodeFSDefault(unicode)`, :3793-3825, with `fs_codec->utf8` set: `unicode_encode_utf8
(unicode, fs_codec->error_handler, fs_codec->errors)` (:3798-3802). The loop fuel is one more than
the length, which the loop never exhausts (`Utf8EncodeStd` and the theorems below). -/
def encodeFSDefault (h : ErrHandler) (a : U8Arg) : Py Bytes :=
  let fuel := match a with
    | .str s _ => s.length + 1
    | .nonStr => 1
  unicodeEncodeUtf8 a (.std h) (fun _ => none) fuel

/-- `error_handler == _Py_ERROR_STRICT`, the `strict` argument of `unicodeDecodeUtf8`. -/
def isStrict : ErrHandler → Bool
  | .strict => true
  | _ => false

/-- `(size_t)size` of a `Py_ssize_t`, as an integer: a negative size wraps to `2**64 + size`. -/
def sizeT (size : Int) : Int := if size < 0 then size + 2 ^ 64 else size

/-- `unicode_decode_utf8(s, size, fs_codec->error_handler, fs_codec->errors, NULL)`, :5310-5399,
with `size` kept apart from the bytes `s` points at (`buf`): the empty singleton for size 0
(:5314-5319), the `get_latin1_char` singleton for one ASCII byte (:5322-5327), `MemoryError` when
`PY_SSIZE_T_MAX - sizeof(PyCompactUnicodeObject) < (size_t)size` (:5331-5334, so every negative
size), and otherwise the decoder over the first `size` bytes (`unicodeDecodeUtf8`, the model of
:5310-5399; its own first two branches are the same as the first two here). `PyUnicode_New`'s
allocation (:5341, :5378) is not modelled: a readable buffer of that size does not exist. -/
def decodeUtf8H (h : ErrHandler) (buf : Bytes) (size : Int) : Py (Str × Kind) :=
  if size = 0 then .ok ([], .ascii)                                         -- :5314-5319
  else if size = 1 ∧ buf.getD 0 0 < 128 then .ok ([buf.getD 0 0], .ascii)   -- :5322-5327
  else if ssizeMax - compactStructSize < sizeT size then .error memoryError -- :5331-5334
  else
    match unicodeDecodeUtf8 (buf.take size.toNat) (.std h) (isStrict h) false (size.toNat + 1) with
    | .ok (r, _) => .ok r
    | .error e => .error e

/-- `PyUnicode_DecodeFSDefaultAndSize(s, size)`, :4025-4058, with `fs_codec->utf8` set
(:4030-4035). -/
def decodeFSDefaultAndSize (h : ErrHandler) (buf : Bytes) (size : Int) : Py (Str × Kind) :=
  decodeUtf8H h buf size

/-- `PyUnicode_DecodeFSDefault(s)`, :4019-4023: `size = (Py_ssize_t)strlen(s)`, the bytes before the
first NUL of the buffer `s` points at (which, being a C string, has one). -/
def decodeFSDefault (h : ErrHandler) (buf : Bytes) : Py (Str × Kind) :=
  decodeFSDefaultAndSize h buf ((buf.takeWhile (· ≠ 0)).length : Int)

/-! ## `PyOS_FSPath` -/

/-- A `str` or `bytes` object, as `PyUnicode_Check`/`PyBytes_Check` see it (subclasses included):
its characters or bytes, whether its type is exactly `str`/`bytes`, and for a `str` whether its
UTF-8 cache has been filled (`unicode_encode_utf8` returns the cache when there is one). -/
inductive SB where
  | str (s : Str) (exact : Bool) (filled : Bool)
  | bytes (b : Bytes) (exact : Bool)
  deriving Repr, DecidableEq

/-- What `__fspath__()` returned. -/
inductive FsRet where
  | sb (v : SB)
  /-- Any other object, by `tp_name`. -/
  | other (tp : String)
  deriving Repr

/-- The argument of `PyOS_FSPath`. An object that is not a `str` or `bytes` is its `tp_name` and
what `_PyObject_LookupSpecial(path, &_Py_ID(__fspath__))` and the call give: the lookup can raise
(a descriptor's `__get__` raising), find nothing or `None`, or find a callable whose call raises or
returns any object. -/
inductive FsObj where
  | sb (v : SB)
  | obj (tp : String) (fspath : Py (Option (Py FsRet)))

/-- Where a result object comes from, which decides its identity: the argument itself, the object
`__fspath__()` returned, or a new object. -/
inductive Src where
  | arg
  | ret
  | new
  deriving Repr, DecidableEq

/-- `_PyType_Name(type)`, Objects/typeobject.c:1541-1554: `tp_name` after its last dot. -/
def typeName (tp : String) : String :=
  String.ofList ((tp.toList.reverse.takeWhile (· ≠ '.')).reverse)

/-- `PyOS_FSPath(path)`, Modules/posixmodule.c:17370-17406. A failed lookup's exception is replaced
by the `TypeError` (:17382-17388 run with it set). -/
def pyosFSPath (a : FsObj) : Py (SB × Src) :=
  match a with
  -- :17378-17380
  | .sb v => .ok (v, .arg)
  | .obj tp look =>
    let notPath : PyExc := .typeError
      s!"expected str, bytes or os.PathLike object, not {tpCutS 200 (typeName tp)}"
    match look with
    -- :17382-17388
    | .error _ => .error notPath
    | .ok none => .error notPath
    | .ok (some call) =>
      -- :17390-17394
      match call with
      | .error e => .error e
      -- :17405
      | .ok (.sb v) => .ok (v, .ret)
      -- :17396-17403
      | .ok (.other tp2) => .error (.typeError
          s!"expected {tpCutS 200 (typeName tp)}.__fspath__() to return str or bytes, not {tpCutS 200 (typeName tp2)}")

/-! ## The converters -/

/-- `Py_CLEANUP_SUPPORTED`, Include/modsupport.h:57. -/
def cleanupSupported : Int := 0x20000

/-- What a converter call does: undefined behaviour, or its `int` result, the variable
`*(PyObject **)addr` after the call, and the exception set. -/
inductive CvR where
  | ub
  | ret (code : Int) (slot : Option (SB × Src)) (exc : Option PyExc)
  deriving Repr

/-- `PyUnicode_FSConverter(arg, addr)`, :4061-4098. `slot` is `*(PyObject **)addr` before the call.
With `arg` NULL it is `Py_DECREF(*addr)`, which a NULL variable makes undefined (`Py_DECREF` does not
check; the documentation requires a strong reference there). -/
def fsConverter (h : ErrHandler) (arg : Option FsObj) (slot : Option (SB × Src)) : CvR :=
  match arg with
  -- :4068-4072
  | none => match slot with
    | none => .ub
    | some _ => .ret 1 none none
  | some a =>
    -- :4073-4076
    match pyosFSPath a with
    | .error e => .ret 0 slot (some e)
    | .ok (path, src) =>
      -- :4077-4087
      let out : Py (Bytes × Bool × Src) :=
        match path with
        | .bytes b ex => .ok (b, ex, src)
        | .str s _ f =>
          match encodeFSDefault h (.str s f) with
          | .error e => .error e
          | .ok b => .ok (b, true, .new)
      match out with
      | .error e => .ret 0 slot (some e)
      | .ok (b, ex, src) =>
        -- :4089-4095
        if b.contains 0 then .ret 0 slot (some (.valueError "embedded null byte"))
        -- :4096-4097
        else .ret cleanupSupported (some (.bytes b ex, src)) none

/-- `PyUnicode_FSDecoder(arg, addr)`, :4101-4143. The `else` branch of :4127-4133 (a path neither
`str` nor `bytes`) is unreachable: `PyOS_FSPath` returns one of the two (its type `SB` here, and
posixmodule.c:17378-17380, :17396-17405). -/
def fsDecoder (h : ErrHandler) (arg : Option FsObj) (slot : Option (SB × Src)) : CvR :=
  match arg with
  -- :4104-4108
  | none => match slot with
    | none => .ub
    | some _ => .ret 1 none none
  | some a =>
    -- :4110-4113
    match pyosFSPath a with
    | .error e => .ret 0 slot (some e)
    | .ok (path, src) =>
      -- :4115-4126
      let out : Py (Str × Bool × Bool × Src) :=
        match path with
        | .str s ex f => .ok (s, ex, f, src)
        | .bytes b _ =>
          match decodeFSDefaultAndSize h b b.length with
          | .error e => .error e
          | .ok (r, _) => .ok (r, true, false, .new)
      match out with
      | .error e => .ret 0 slot (some e)
      | .ok (s, ex, f, src) =>
        -- :4135-4140
        if s.contains 0 then .ret 0 slot (some (.valueError "embedded null character"))
        -- :4141-4142
        else .ret cleanupSupported (some (.str s ex f, src)) none

end PyLean.UnicodeObj.CapiFs
