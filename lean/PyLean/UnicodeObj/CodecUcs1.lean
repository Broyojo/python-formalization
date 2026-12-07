import PyLean.UnicodeObj.CodecUtf8EncThm
import PyLean.UnicodeObj.MethPadProps

/-!
The 3.15.2 Latin-1 and ASCII codecs: `unicode_encode_ucs1` (Objects/unicodeobject.c:7245-7425),
its callers `_PyUnicode_AsLatin1String` (:7428-7442) and `_PyUnicode_AsASCIIString` (:7552-7564),
the wrappers `PyUnicode_AsLatin1String` (:7445-7448) and `PyUnicode_AsASCIIString` (:7567-7570), and
the decoder `PyUnicode_DecodeLatin1` (:7136-7142) with `_PyUnicode_FromUCS1` (:2172-2192).

The encoder writes into a `PyBytesWriter` created with one byte per character (:7265-7273). An
encodable character is written without a check (:7280-7284). At a character at or above `limit` it
collects the run of such characters (:7286-7293) and switches on the handler (:7302-7406):
`replace` writes one `?` per character into the bytes reserved for them (:7307-7310);
`backslashreplace` and `xmlcharrefreplace` first take back the reserved bytes (`writer->size -= ...`,
:7317, :7327) and the helpers grow the writer by what they write (unicodeobject.c:763-825,
:830-891); `surrogateescape` writes the byte each U+DC80..U+DCFF stands for (:7335-7346) and hands the
rest of the run to the registered handler (:7347-7351); the `default:` branch calls the handler
(:7352-7357), grows the writer by one byte per character it goes back over or takes back one byte per
character it skips (:7358-7373), checks a `str` replacement (`PyUnicode_KIND(rep) == 1BYTE` for
Latin-1, `PyUnicode_IS_ASCII(rep)` for ASCII, :7376-7396), then grows the writer by the replacement and
copies it (:7398-7405). The writer `U8W` and its operations are those of CodecUtf8Enc.lean.

Abstractions (the same as CodecUtf8Enc.lean):
* `writer->overallocate` only changes how much is allocated, not `writer->size`; not modelled.
* MemoryError from the allocator and `PyBytesWriter_Grow`'s `grow > PY_SSIZE_T_MAX - size` check are
  not modelled; the explicit size checks of the two helpers are (`replWrite`).
* The handler sees `exc.object`; the encoder never reads it back (CodecCallback.lean).
* `errors` names a handler as `_Py_GetErrorHandler` does (unicodeobject.c:469-493): `.std h` for the
  names it knows; `surrogatepass` and `namereplace` reach the `default:` branch here, which calls the
  registered handler of that name, as it calls a user's function (`.custom`).
* A canonical `str` has `PyUnicode_KIND == PyUnicode_1BYTE_KIND` exactly when every character is
  below 256, and `PyUnicode_IS_ASCII` exactly when every character is below 128 (`canonicalKind`).
-/

namespace PyLean.UnicodeObj

open PyLean

/-- `encoding` of `unicode_encode_ucs1`, unicodeobject.c:7253. -/
def u1Enc (limit : Nat) : String := if limit == 256 then "latin-1" else "ascii"

/-- `reason`, unicodeobject.c:7254. -/
def u1Reason (limit : Nat) : String :=
  if limit == 256 then "ordinal not in range(256)" else "ordinal not in range(128)"

/-- `while ((collend < size) && (PyUnicode_READ(kind, data, collend) >= limit)) ++collend;`,
unicodeobject.c:7292-7293, from the character after the first unencodable one. -/
def u1RunLen (limit : Nat) (l : List Nat) : Nat := (l.takeWhile (fun c => decide (limit ≤ c))).length

/-- The `while (pos < size)` loop of `unicode_encode_ucs1`, unicodeobject.c:7276-7411, with any
handler. `pos` is the index of the next character. -/
def u1Loop (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit : Nat) :
    Nat → List EncView → Nat → U8W → U8W × Py Unit
  | 0, _, _, w => (w, .error .modelFuel)
  | fuel + 1, hist, pos, w =>
    match input.drop pos with
    | [] => (w, .ok ())
    | ch :: rest =>
      if ch < limit then
        -- :7280-7284
        u1Loop H nameOf input limit fuel hist (pos + 1) (w.put [ch])
      else
        let collstart := pos
        let collend := pos + 1 + u1RunLen limit rest
        let enc := u1Enc limit
        let reason := u1Reason limit
        let run := (input.drop collstart).take (collend - collstart)
        -- the `default:` branch, :7352-7406, from `collstart`
        let viaHandler (collstart : Nat) (w : U8W) : U8W × Py Unit :=
          match encHandlerStep H nameOf enc .unknown reason input hist collstart collend with
          | .error e => (w, .error e)
          | .ok (hist', rep, newpos) =>
            let w := if newpos < collstart then w.grow (collstart - newpos)
              else w.shrink (newpos - collstart)
            match rep with
            | .bytes b => u1Loop H nameOf input limit fuel hist' newpos ((w.grow b.length).put b)
            | .str r =>
              if r.all (· < limit) then
                u1Loop H nameOf input limit fuel hist' newpos ((w.grow r.length).put r)
              else (w, .error (encodeError enc input collstart collend reason))
        match H with
        | .std .strict => (w, .error (encodeError enc input collstart collend reason))
        | .std .replace =>
          u1Loop H nameOf input limit fuel hist collend (w.put (List.replicate (collend - collstart) 63))
        | .std .ignore => u1Loop H nameOf input limit fuel hist collend w
        | .std .backslashreplace =>
          match replWrite bsIncr escapeEncodeChar (w.shrink (collend - collstart)) run with
          | .error e => (w, .error e)
          | .ok w' => u1Loop H nameOf input limit fuel hist collend w'
        | .std .xmlcharrefreplace =>
          match replWrite xmlIncr xmlRef (w.shrink (collend - collstart)) run with
          | .error e => (w, .error e)
          | .ok w' => u1Loop H nameOf input limit fuel hist collend w'
        | .std .surrogateescape =>
          let k := (run.takeWhile escapable).length
          let w := w.put ((run.take k).map (· - 0xdc00))
          if collstart + k ≥ collend then u1Loop H nameOf input limit fuel hist collend w
          else viaHandler (collstart + k) w
        | _ => viaHandler collstart w

/-- `unicode_encode_ucs1` after its `size == 0` check: the writer of `size` bytes and the loop,
unicodeobject.c:7265-7411. -/
def ucs1Encoder (s : Str) (limit : Nat) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) :
    U8W × Py Unit :=
  u1Loop H nameOf s limit fuel [] 0 { out := [], size := (s.length : Int) }

/-- `unicode_encode_ucs1`, unicodeobject.c:7245-7425: the empty string, then the loop and
`PyBytesWriter_FinishWithPointer`. -/
def ucs1EncodeC (s : Str) (limit : Nat) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) : Py Bytes :=
  if s.isEmpty then .ok []
  else
    let r := ucs1Encoder s limit H nameOf fuel
    u8Finish r.1 r.2

/-- The `PyObject *unicode` of the encoders: a `str`, or any other object. -/
inductive U1Arg where
  | str (s : Str)
  | nonStr

/-- `_PyUnicode_AsLatin1String`, unicodeobject.c:7428-7442 (`str.encode('latin-1', errors)`,
`codecs.latin_1_encode`): `PyUnicode_Check`, the one-byte-kind fast path, the encoder. -/
def asLatin1StringErr (a : U1Arg) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) : Py Bytes :=
  match a with
  | .nonStr => .error badArgument
  | .str s =>
    if (canonicalKind s).width == 1 then .ok s
    else ucs1EncodeC s 256 H nameOf fuel

/-- `PyUnicode_AsLatin1String`, unicodeobject.c:7445-7448: `errors` NULL, so strict. -/
def asLatin1String (a : U1Arg) (fuel : Nat) : Py Bytes :=
  asLatin1StringErr a (.std .strict) (fun _ => none) fuel

/-- `_PyUnicode_AsASCIIString`, unicodeobject.c:7552-7564 (`str.encode('ascii', errors)`,
`codecs.ascii_encode`): `PyUnicode_Check`, the ASCII fast path, the encoder. -/
def asAsciiStringErr (a : U1Arg) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) : Py Bytes :=
  match a with
  | .nonStr => .error badArgument
  | .str s =>
    if canonicalKind s == .ascii then .ok s
    else ucs1EncodeC s 128 H nameOf fuel

/-- `PyUnicode_AsASCIIString`, unicodeobject.c:7567-7570: `errors` NULL, so strict. -/
def asAsciiString (a : U1Arg) (fuel : Nat) : Py Bytes :=
  asAsciiStringErr a (.std .strict) (fun _ => none) fuel

/-! ## The decoder -/

/-- `_PyUnicode_FromUCS1`, unicodeobject.c:2172-2192: the empty string, the cached one-character
string of `get_latin1_char` (:1827-1831, whose kind is that of its character), and otherwise
`PyUnicode_New(size, max_char)` with `max_char` from `ucs1lib_find_max_char` and the bytes copied.
Returns the characters and the kind of the object. -/
def fromUCS1 (u : Bytes) : Py (Str × Kind) :=
  if u.length = 0 then .ok ([], .ascii)
  else if u.length = 1 then .ok (u, kindOfMax (u.getD 0 0))
  else
    let maxChar := maxCharOf u
    match pyUnicodeNew u.length maxChar with
    | .error e => .error e
    | .ok () => .ok (u, kindOfMax maxChar)

/-- `PyUnicode_DecodeLatin1`, unicodeobject.c:7136-7142: `errors` is not read. -/
def latin1DecodeC (s : Bytes) (_errors : DH) : Py (Str × Kind) := fromUCS1 s

end PyLean.UnicodeObj
