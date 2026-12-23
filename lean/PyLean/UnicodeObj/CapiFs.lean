import PyLean.UnicodeObj.CodecUtf8EncThm
import PyLean.UnicodeObj.ObjectUtf8Writer
import PyLean.UnicodeObj.MethPad

/-!
The filesystem encoding functions of the `str` C API, Objects/unicodeobject.c, CPython 3.15.2:
`PyUnicode_EncodeFSDefault` (:3793-3825), `PyUnicode_DecodeFSDefault` (:4019-4023),
`PyUnicode_DecodeFSDefaultAndSize` (:4025-4058), `PyUnicode_FSConverter` (:4061-4098) and
`PyUnicode_FSDecoder` (:4101-4143), with `PyOS_FSPath` (Modules/posixmodule.c:17370-17406), which
the two converters call.

**Scope: the UTF-8 filesystem codec with `surrogateescape`.** The encode and decode functions
branch on `interp->unicode.fs_codec` (:3798, :4030). Once `_PyUnicode_InitEncodings` has run and
the filesystem encoding is UTF-8, `fs_codec->utf8` is set (`init_fs_codec`, :14883-14937) and they
are `unicode_encode_utf8` / `unicode_decode_utf8` with the codec's error handler (the `fs_codec->utf8`
branches, :3798-3802 and :4030-4035). That is the configuration of every POSIX interpreter in UTF-8
mode or under a UTF-8 locale, and of every interpreter built with `_Py_FORCE_UTF8_FS_ENCODING`
(macOS, Android, VxWorks, WASI); the error handler is `surrogateescape` there unless
`PyConfig.filesystem_errors` says otherwise (Doc/c-api/init_config.rst:1437-1452: "On other
platforms: use "surrogateescape" by default"), and the model fixes it to `surrogateescape`
(`_Py_ERROR_SURROGATEESCAPE`). The difftest platform runs UTF-8 mode with `surrogateescape`
(`sys.getfilesystemencoding()` 'utf-8', `sys.getfilesystemencodeerrors()` 'surrogateescape'). Out of
scope, because what they compute is the C library's locale or another codec: `fs_codec->encoding` set
and not UTF-8 (`PyUnicode_AsEncodedString` / `PyUnicode_Decode` by name, :3804-3808, :4037-4041),
and the branch before `_PyUnicode_InitEncodings` (:3810-3824, :4043-4057: `unicode_encode_locale` /
`unicode_decode_locale`, or with `_Py_FORCE_UTF8_FS_ENCODING` the UTF-8 codec with the configured
handler).

**Allocation.** Every allocation on the path of a result goes through an oracle `A : FsAlloc`, which
may refuse any of them (`MemoryError`), and the deterministic size checks in front of each are
written out: `PyUnicode_New` (:1277-1335), `_PyUnicode_ResizeCompact` (:1073-1133),
`_PyBytes_FromSize` (Objects/bytesobject.c:91-121), `PyBytes_FromStringAndSize` (:123-149),
`byteswriter_create` / `byteswriter_resize` (:3731-3835) and `PyBytesWriter_FinishWithSize`
(:3865-3923) with `_PyBytes_ResizeKeepOnError` (:3418-3471) and `bytes_resize_inplace`
(:3359-3401). The encoder's error path is modelled too: before the `UnicodeEncodeError` of a
refused surrogate can be raised, `unicode_encode_call_errorhandler` looks the handler up by name
(`PyCodec_LookupError`, Python/codecs.c:646-662, whose `PyDict_GetItemStringRef` makes a `str` of
the name, Objects/dictobject.c:5524-5534), creates the exception object (`make_encode_exception`,
unicodeobject.c:7146-7155) and calls the handler, whose `PyBytes_FromStringAndSize(NULL, slen)`
(Python/codecs.c:1427-1431) comes before it re-raises; a refusal at any of the three is
`MemoryError`. Not modelled: the allocations of the `TypeError`s of `PyOS_FSPath`, where a refusal
would replace that exception by `MemoryError`; and `__fspath__`, whose outcome is an input.

`encodeFSCore`, `decodeUtf8H`, `decodeFSCore` and `decodeFSCoreZ` are the same functions with every
allocation succeeding and no size check but those of the codec (`CapiFsAlloc.lean` proves what the
mirrors give in terms of them); the theorems of `CapiFsEnc.lean` and `CapiFsDec.lean` are about
those.
-/

namespace PyLean.UnicodeObj.CapiFs

open PyLean PyLean.UnicodeObj

/-! ## Encode and decode -/

/-- `PyUnicode_EncodeFSDefault(unicode)`, :3793-3825, with `fs_codec->utf8` set (`unicode_encode_utf8
(unicode, fs_codec->error_handler, fs_codec->errors)`, :3798-3802) and every allocation succeeding:
the codec model `unicodeEncodeUtf8`. The loop fuel is one more than the length, which the loop never
exhausts (`Utf8EncodeStd` and the theorems below). `encodeFSDefault` is the mirror with the
allocations. -/
def encodeFSCore (h : ErrHandler) (a : U8Arg) : Py Bytes :=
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
:5310-5399; its own first two branches are the same as the first two here), with every allocation
succeeding and none of `PyUnicode_New`'s size limits: the reading `decodeUtf8A` reduces to when the
allocator never refuses and the result fits (`CapiFsAlloc.lean`). -/
def decodeUtf8H (h : ErrHandler) (buf : Bytes) (size : Int) : Py (Str × Kind) :=
  if size = 0 then .ok ([], .ascii)                                         -- :5314-5319
  else if size = 1 ∧ buf.getD 0 0 < 128 then .ok ([buf.getD 0 0], .ascii)   -- :5322-5327
  else if ssizeMax - compactStructSize < sizeT size then .error memoryError -- :5331-5334
  else
    match unicodeDecodeUtf8 (buf.take size.toNat) (.std h) (isStrict h) false (size.toNat + 1) with
    | .ok (r, _) => .ok r
    | .error e => .error e

/-- `decodeUtf8H`, as `PyUnicode_DecodeFSDefaultAndSize` (:4025-4058, `fs_codec->utf8` branch
:4030-4035) calls it, with every allocation succeeding. -/
def decodeFSCore (h : ErrHandler) (buf : Bytes) (size : Int) : Py (Str × Kind) :=
  decodeUtf8H h buf size

/-- `decodeFSCore` of `strlen(s)` bytes, as `PyUnicode_DecodeFSDefault` (:4019-4023) calls it. -/
def decodeFSCoreZ (h : ErrHandler) (buf : Bytes) : Py (Str × Kind) :=
  decodeFSCore h buf ((buf.takeWhile (· ≠ 0)).length : Int)

/-! ## Allocation -/

/-- An allocation the oracle may refuse: `bytes` asked of `PyMem_Malloc`, `PyObject_Malloc` or
`PyObject_Realloc`; or one of the two object creations of the encoder's error path that are not a
single sized request: `lookup`, the `str` `PyCodec_LookupError(errors)` makes of the handler's
name to look it up (`unicode_encode_call_errorhandler` :7201-7205; Python/codecs.c:654,
Objects/dictobject.c:5526-5530), and `excObj`, the `UnicodeEncodeError` that
`make_encode_exception` creates with `PyObject_CallFunction(PyExc_UnicodeEncodeError, "sOnns", ...)`
(:7209-7212, :7152-7155; its argument tuple, the `str` of the encoding and the reason, and the
object). The handler's own bytes object is an `obj` request (`_PyBytes_FromSize`). -/
inductive FsReq where
  | mem (bytes : Nat)
  | obj (bytes : Nat)
  | realloc (bytes : Nat)
  | lookup
  | excObj
  deriving Repr, DecidableEq

/-- The allocator: `true` refuses the request. -/
abbrev FsAlloc := FsReq → Bool

/-- An allocator that never refuses. -/
def fsNoFail : FsAlloc := fun _ => false

/-- An allocator that refuses every object allocation (`PyObject_Malloc`, `PyObject_Realloc`, the
handler lookup and the exception object) but not the `PyMem_Malloc` of a `PyBytesWriter`: `_testcapi.call_with_nomemory(0, 0, ...)` as the
difftest runs it, where every hooked allocation fails but the writer comes from the free list
(`_Py_FREELIST_POP_MEM(bytes_writers)`, bytesobject.c:3809, filled by every earlier writer). -/
def fsObjFail : FsAlloc
  | .mem _ => false
  | _ => true

/-- `size > ((PY_SSIZE_T_MAX - struct_size) / char_size - 1)`, the size limit of `PyUnicode_New`
(:1325-1326) and of `_PyUnicode_ResizeCompact` (:1100-1103), for a str whose largest character is
`m` (`char_size`, `struct_size`: `newSizes`, :1293-1317 and :1094-1098). -/
def newLimit (m : Nat) : Int := (ssizeMax - (newSizes m).2) / (newSizes m).1 - 1

/-- `PyUnicode_New(size, maxchar)`, :1277-1335: the empty singleton (:1281-1283), `SystemError` for a
`maxchar` above U+10FFFF (:1309-1314) or a negative size (:1320-1324), the size limit (:1325-1326),
then `PyObject_Malloc(struct_size + (size + 1) * char_size)` (:1332-1335). -/
def uNew (A : FsAlloc) (size : Int) (maxchar : Nat) : Py Unit :=
  if size = 0 then .ok ()
  else if maxchar > maxUnicode then
    .error (.named "SystemError" "invalid maximum character passed to PyUnicode_New")
  else if size < 0 then .error (.named "SystemError" "Negative size passed to PyUnicode_New")
  else if size > newLimit maxchar then .error memoryError
  else if A (.obj ((newSizes maxchar).2 + (size + 1) * (newSizes maxchar).1).toNat) then
    .error memoryError
  else .ok ()

/-- `_PyUnicode_ResizeCompact(unicode, length)`, :1073-1133, of the buffer of the writer of
`unicode_decode_utf8`, whose `PyUnicode_MAX_CHAR_VALUE` is `cap`: the writer made it, so it is
modifiable (:1084-1091 not taken) and has no UTF-8 cache (:1106-1110); the size limit (:1094-1103),
then `PyObject_Realloc(unicode, struct_size + (length + 1) * char_size)` (:1104, :1116-1121). -/
def uResize (A : FsAlloc) (cap : Nat) (length : Nat) : Py Unit :=
  if (length : Int) > newLimit cap then .error memoryError
  else if A (.realloc ((newSizes cap).2 + (length + 1) * (newSizes cap).1).toNat) then
    .error memoryError
  else .ok ()

/-- The buffer changes of `unicode_decode_utf8_impl` (:5187-5306) in the writer of
`unicode_decode_utf8`, whose `size` is the number of input bytes (:5378, :5385, and no write needs
more: each character the loop writes consumes at least one byte, so `newlen > writer->size` at
unicode_writer.c:195 is never true and `writer->overallocate` (0, :151) never matters). `cap` is
`writer->maxchar`. Going through the written characters in order: a character above `cap` is one the
`ucs*lib_utf8_decode` of the current kind does not store (Objects/stringlib/codecs.h; it returns it),
so `_PyUnicodeWriter_WriteCharInline(writer, ch)` (:5244) calls `_PyUnicodeWriter_PrepareInternal(
writer, 1, ch)`, which makes `PyUnicode_New(writer->size, ch)` (unicode_writer.c:222-230) and copies;
an escaped byte U+DC80..U+DCFF written into a one-byte buffer comes after
`_PyUnicodeWriter_PrepareKind(writer, 2)` (:5267), which is `PyUnicode_New(writer->size, 0xffff)`
(unicode_writer.c:237-256, :222-230), the same size, kind and struct as for the character itself.
Either way the new `writer->maxchar` is the largest value of that kind. A refusal or a size limit is
`MemoryError` (:5245, :5268, then `onError`, :5302-5305, and `NULL`, :5395-5396). -/
def widen (A : FsAlloc) (size : Int) : Nat → Str → Py Nat
  | cap, [] => .ok cap
  | cap, c :: t =>
    if c ≤ cap then widen A size cap t
    else match uNew A size c with
      | .error e => .error e
      | .ok () => widen A size (capOf (kindOfMax c)) t

/-- `_PyUnicodeWriter_Finish(&writer)`, unicode_writer.c:587-616, at :5398: nothing written is the
empty string (:591-594); the writer owns its buffer (`readonly` 0, :599-602 not taken); a buffer
longer than what was written is cut by `_PyUnicode_ResizeCompact` (:604-612). `_PyUnicode_Result`
(unicodeobject.c:718-746) changes the object, not the text or kind. -/
def finishW (A : FsAlloc) (cap : Nat) (size : Int) (r : Str × Kind) : Py (Str × Kind) :=
  if r.1.length = 0 then .ok ([], .ascii)
  else if (r.1.length : Int) = size then .ok r
  else
    match uResize A cap r.1.length with
    | .error e => .error e
    | .ok () => .ok r

/-- `unicode_decode_utf8(s, size, _Py_ERROR_SURROGATEESCAPE, errors, NULL)`, :5310-5399. The empty
singleton (:5314-5319), the `get_latin1_char` singleton for one ASCII byte (:5322-5327), `MemoryError`
when `PY_SSIZE_T_MAX - sizeof(PyCompactUnicodeObject) < (size_t)size` (:5331-5334, so every negative
size); then over the first `size` bytes `b`: all ASCII (`find_first_nonascii`, :5339-5340, which is
`asciiPrefix`) is `PyUnicode_New(size, 127)` and a copy (:5341-5349); otherwise `maxchr` 127 and
`maxsize` `size` (the strict branch :5361-5377 is not taken for this handler), `PyUnicode_New(maxsize,
maxchr)` (:5378-5381), the loop (:5383-5397; the text it writes is the codec model
`unicodeDecodeUtf8`, whose early branches are the ones above, and the buffer changes are `widen`),
and `_PyUnicodeWriter_Finish` (:5398, `finishW`). -/
def decodeUtf8A (A : FsAlloc) (buf : Bytes) (size : Int) : Py (Str × Kind) :=
  if size = 0 then .ok ([], .ascii)                                         -- :5314-5319
  else if size = 1 ∧ buf.getD 0 0 < 128 then .ok ([buf.getD 0 0], .ascii)   -- :5322-5327
  else if ssizeMax - compactStructSize < sizeT size then .error memoryError -- :5331-5334
  else
    let b := buf.take size.toNat
    if (asciiPrefix b).length = b.length then                               -- :5339-5340
      match uNew A size 127 with                                            -- :5341-5344
      | .error e => .error e
      | .ok () => .ok (b, .ascii)                                           -- :5345-5349
    else
      match uNew A size 127 with                                            -- :5352-5381
      | .error e => .error e
      | .ok () =>
        match unicodeDecodeUtf8 b (.std .surrogateescape) false false (size.toNat + 1) with
        | .error e => .error e
        | .ok (r, _) =>
          match widen A size 127 r.1 with                                   -- :5383-5397
          | .error e => .error e
          | .ok cap => finishW A cap size r                                 -- :5398

/-- `PyUnicode_DecodeFSDefaultAndSize(s, size)`, :4025-4058, with `fs_codec->utf8` set: the
`unicode_decode_utf8` call of :4030-4035. -/
def decodeFSDefaultAndSize (A : FsAlloc) (buf : Bytes) (size : Int) : Py (Str × Kind) :=
  decodeUtf8A A buf size

/-- `PyUnicode_DecodeFSDefault(s)`, :4019-4023: `size = (Py_ssize_t)strlen(s)`, the bytes before the
first NUL of the buffer `s` points at (which, being a C string, has one). -/
def decodeFSDefault (A : FsAlloc) (buf : Bytes) : Py (Str × Kind) :=
  decodeFSDefaultAndSize A buf ((buf.takeWhile (· ≠ 0)).length : Int)

/-- `PyBytesObject_SIZE`, `offsetof(PyBytesObject, ob_sval) + 1` (Objects/bytesobject.c:30,
Include/internal/pycore_bytesobject.h:74; `sys.getsizeof(b'') == 33`). -/
def bytesObjSize : Int := 33

/-- `sizeof(PyBytesWriter)`, Include/internal/pycore_bytesobject.h:96-102 (256 + 8 + 8 + 4 + 4). -/
def bytesWriterSize : Nat := 280

/-- The `OverflowError` of `_PyBytes_FromSize` (bytesobject.c:101-105) and `bytes_resize_inplace`
(:3371-3375). -/
def bytesTooLarge : PyExc := .overflowError "byte string is too large"

/-- `_PyBytes_FromSize(size, 0)`, bytesobject.c:91-121: the empty singleton for 0 (:97-99), the size
check (:101-105), `PyObject_Malloc(PyBytesObject_SIZE + size)` (:111-114). -/
def bytesFromSize (A : FsAlloc) (n : Nat) : Py Unit :=
  if n = 0 then .ok ()
  else if (n : Int) > ssizeMax - bytesObjSize then .error bytesTooLarge
  else if A (.obj (bytesObjSize + n).toNat) then .error memoryError
  else .ok ()

/-- `PyBytes_FromStringAndSize(str, size)` with `str` not NULL and `size >= 0`, bytesobject.c:123-149:
the `CHARACTER` singleton for one byte (:132-136), the empty singleton (:137-139), else a new object
(:141-143) and the copy. -/
def bytesFromStr (A : FsAlloc) (b : Bytes) : Py Bytes :=
  if b.length = 1 then .ok b
  else if b.length = 0 then .ok []
  else match bytesFromSize A b.length with
    | .error e => .error e
    | .ok () => .ok b

/-- `PyBytesWriter_Create(size)`, bytesobject.c:3837-3841, `byteswriter_create(size, 0)`
(:3802-3835) for `size >= 0`: the writer from the free list or `PyMem_Malloc` (:3809-3816; a refusal
here is an empty free list and a failed malloc), then `byteswriter_resize(writer, size, 0)`
(:3822-3828), which keeps the 256-byte inline buffer for `size <= 256` (:3735-3739) and otherwise
makes `PyBytes_FromStringAndSize(NULL, size)` (:3776-3780, which is `_PyBytes_FromSize`, :127-143).
The result says whether `writer->obj` is set. -/
def bwCreate (A : FsAlloc) (size : Nat) : Py Bool :=
  if A (.mem bytesWriterSize) then .error memoryError
  else if 1 ≤ size ∧ 256 < size then
    match bytesFromSize A size with
    | .error e => .error e
    | .ok () => .ok true
  else .ok false

/-- `PyBytesWriter_FinishWithSize(writer, size)`, bytesobject.c:3865-3923, after its two checks
(:3872-3880, `u8Finish`), for a bytes writer whose `writer->obj` is set (`hasObj`, of `objSize`
bytes) or not: the empty singleton (:3883-3884); with an object, `_PyBytes_Resize` to the size
written unless it is already that (:3894-3900), which for the writer's own object (nonempty, uniquely
referenced, never hashed, :3418-3471) is `bytes_resize_inplace` (:3359-3401: the size check, then
`PyObject_Realloc`); with the inline buffer, `PyBytes_FromStringAndSize` of it (:3907-3908). -/
def bwFinish (A : FsAlloc) (hasObj : Bool) (objSize : Nat) (out : Bytes) : Py Bytes :=
  if out.length = 0 then .ok []
  else if hasObj then
    if out.length = objSize then .ok out
    else if (out.length : Int) > ssizeMax - bytesObjSize then .error bytesTooLarge
    else if A (.realloc (bytesObjSize + out.length).toNat) then .error memoryError
    else .ok out
  else bytesFromStr A out

/-- The `(startpos, endpos)` of the one `unicode_encode_call_errorhandler` call the `surrogateescape`
encoder makes, if it makes one: the loop of `STRINGLIB(utf8_encoder)` (Objects/stringlib/codecs.h:
298-466) from index `i`, which passes over a character that is not a surrogate, and at a surrogate
takes the run of surrogates from it (`endpos`, :323-327), writes its escapable prefix
(:372-378) and goes on after the run if all of it was escaped (:379-382), else calls the handler
from the first character it could not escape (:383-390). The handler re-raises (below), so there is
no later call. -/
def seCallFrom (input : Str) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, i =>
    match input.drop i with
    | [] => none
    | ch :: rest =>
      if !isSurrogate ch then seCallFrom input fuel (i + 1)
      else
        let endpos := i + 1 + surRunLen rest
        let run := (input.drop i).take (endpos - i)
        let k := (run.takeWhile escapable).length
        if i + k ≥ endpos then seCallFrom input fuel endpos
        else some (i + k, endpos)

/-- `unicode_encode_call_errorhandler(errors, &error_handler_obj, "utf-8", "surrogates not allowed",
unicode, &exc, startpos, endpos, &newpos)` (codecs.h:386-390, unicodeobject.c:7188-7242) for the
`surrogateescape` handler, on the first call (`*errorHandler` and `*exceptionObject` both NULL),
where `bad` is the `UnicodeEncodeError` it raises when nothing is refused: `PyCodec_LookupError`
(:7201-7205; a `str` of the name, `lookup`), `make_encode_exception` (:7209-7212, `excObj`), then
`PyObject_CallOneArg(handler, exc)` (:7214), a `METH_O` builtin (no allocation), which is
`_PyCodec_SurrogateEscapeUnicodeEncodeError` (Python/codecs.c:1415-1448): `slen = endpos - startpos`
(`_PyUnicodeError_GetParams`, Objects/exceptions.c:3383-3431), `PyBytes_FromStringAndSize(NULL,
slen)` (:1427-1431; `slen >= 1`, so `_PyBytes_FromSize`, bytesobject.c:141), and at the character at
`startpos`, which is outside U+DC80..U+DCFF, `PyErr_SetObject` of the exception itself (:1434-1441).
A refusal is `MemoryError`. -/
def seHandlerCall (A : FsAlloc) (startpos endpos : Nat) (bad : PyExc) : Py Bytes :=
  if A .lookup then .error memoryError
  else if A .excObj then .error memoryError
  else match bytesFromSize A (endpos - startpos) with
    | .error e => .error e
    | .ok () => .error bad

/-- `PyUnicode_EncodeFSDefault(unicode)`, :3793-3825, with `fs_codec->utf8` set: `unicode_encode_utf8
(unicode, _Py_ERROR_SURROGATEESCAPE, errors)` (:3798-3802), unicodeobject.c:5739-5782. Not a `str`
is `PyErr_BadArgument` (:5742-5745); a UTF-8 cache (an ASCII string's characters, or the cache
`unicode_fill_utf8` filled) is copied by `PyBytes_FromStringAndSize` (:5747-5749); otherwise
`STRINGLIB(utf8_encoder)` (Objects/stringlib/codecs.h:260-482): the size check (:282-287), the
writer of `size * max_char_size` bytes (:289-293), the loop (`u8EncLoop`, the codec model, for the
bytes written and the exception; with this handler it never grows the writer), whose one handler
call, if any (`seCallFrom`), makes the allocations of `seHandlerCall` before the
`UnicodeEncodeError` the handler re-raises, then `PyBytesWriter_FinishWithPointer` (:5781;
bytesobject.c:3932-3937). -/
def encodeFSDefault (A : FsAlloc) (a : U8Arg) : Py Bytes :=
  match a with
  | .nonStr => .error badArgument
  | .str s filled =>
    match utf8CacheOf s filled with
    | some b => bytesFromStr A b
    | none =>
      let mcs := mcsOf (canonicalKind s)
      if (s.length : Int) > ssizeMax / mcs then .error wideMemoryError
      else
        match bwCreate A (mcs * s.length) with
        | .error e => .error e
        | .ok hasObj =>
          let r := u8EncLoop (.std .surrogateescape) (fun _ => none) s mcs (s.length + 1) [] 0
            { out := [], size := ((mcs * s.length : Nat) : Int) }
          match u8Finish r.1 r.2 with
          | .error e =>
            match seCallFrom s (s.length + 1) 0 with
            | some (p, q) => seHandlerCall A p q e
            | none => .error e
          | .ok out => bwFinish A hasObj (mcs * s.length) out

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

/-- `_PyType_Name(type)`, Objects/typeobject.c:1542-1554: `tp_name` after its last dot. -/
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
def fsConverter (A : FsAlloc) (arg : Option FsObj) (slot : Option (SB × Src)) : CvR :=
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
          match encodeFSDefault A (.str s f) with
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
def fsDecoder (A : FsAlloc) (arg : Option FsObj) (slot : Option (SB × Src)) : CvR :=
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
          match decodeFSDefaultAndSize A b b.length with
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
