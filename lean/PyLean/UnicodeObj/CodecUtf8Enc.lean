import PyLean.UnicodeObj.CodecUtf8Dec

/-!
The 3.15.2 UTF-8 encoder: `STRINGLIB(utf8_encoder)` (Objects/stringlib/codecs.h:258-482), its
callers `unicode_encode_utf8` (Objects/unicodeobject.c:5739-5782) and `unicode_fill_utf8`
(:5785-5833), the wrappers `_PyUnicode_AsUTF8String` (:5836-5839) and `PyUnicode_AsUTF8String`
(:5843-5846), and the separate wide-character encoder `_Py_EncodeUTF8Ex` (:5607-5728).

3.15 moved the encoder to `PyBytesWriter`. The writer is created with `size * max_char_size`
bytes (codecs.h:282-293, `max_char_size` 2, 3 or 4 by kind, :273-279). A run of surrogates is
handled at once (:316-327). `backslashreplace` and `xmlcharrefreplace` first take back the bytes
reserved for the run (`writer->size -= ...`, :354, :364) and the helpers grow the writer by
what they write (unicodeobject.c:763-823, :830-891). The `default:` branch calls the error handler
(codecs.h:386-391); when the handler sends the loop back it grows the writer by `max_char_size`
for each character it will encode again (:393-401), and otherwise takes back the bytes reserved for
the characters it skips (:402-407); then it grows the writer by the replacement and copies it
(:428-434). `PyBytesWriter_FinishWithPointer` refuses a pointer past `writer->size` with
`ValueError: size larger than allocated size` (Objects/bytesobject.c:3877-3880, :3933-3937).

`U8W` is the writer: the bytes written, `writer->size`, and whether every write so far stayed within
`writer->size`. A write past `writer->size` is past what the encoder asked for, and past the
256-byte inline buffer or the bytes object it is past the allocation (bytesobject.c:3681-3692).
`writer->size` is an `Int` because C lowers it with `-=`.

Abstractions:
* The three instantiations differ in `max_char_size` and in the branches the kind cannot reach (a
  UCS-1 string has no surrogate and no character above U+07FF, a UCS-2 one none above U+FFFF), so
  one loop with `mcsOf (canonicalKind s)` covers them; the bytes of a character are `utf8EncodeChar`
  (CodecUtf8.lean), the `>>`/`&`/`|` of :300-314 and :446-461 as `/`, `%`, `+` on disjoint bits.
* `writer->overallocate` only changes how much is allocated, not `writer->size`; not modelled.
* MemoryError from the allocator, and `PyBytesWriter_Grow`'s `grow > PY_SSIZE_T_MAX - size`
  check, are not modelled: `writer->size` stays below `4 * len` plus the replacements. The explicit
  size checks of the encoder and of the helpers are.
* The handler sees `exc.object`; an encoder never reads it back (CodecCallback.lean).
* `errors` names a handler as `_Py_GetErrorHandler` does (unicodeobject.c:469-493): `.std h` for the
  seven names it knows (and `namereplace`, which it calls `_Py_ERROR_OTHER` and so reaches the
  `default:` branch, as `strict` does); a registered function otherwise.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- The writer: bytes written, `writer->size`, and whether every write stayed within it. -/
structure U8W where
  out : Bytes
  size : Int
  fits : Bool := true
  deriving Repr, DecidableEq

/-- `*p++ = ...` for each byte of `b`. -/
def U8W.put (w : U8W) (b : Bytes) : U8W :=
  { out := w.out ++ b, size := w.size,
    fits := w.fits && decide (((w.out.length + b.length : Nat) : Int) ≤ w.size) }

/-- `PyBytesWriter_GrowAndUpdatePointer(writer, n, p)`: `writer->size += n`
(Objects/bytesobject.c:4027-4035, :3994-4025). -/
def U8W.grow (w : U8W) (n : Nat) : U8W := { w with size := w.size + n }

/-- `writer->size -= n`. -/
def U8W.shrink (w : U8W) (n : Nat) : U8W := { w with size := w.size - n }

/-- `max_char_size`, codecs.h:273-279: 2 for UCS-1 (and ASCII), 3 for UCS-2, 4 for UCS-4. -/
def mcsOf : Kind → Nat
  | .ascii | .ucs1 => 2
  | .ucs2 => 3
  | .ucs4 => 4

/-- `while ((endpos < size) && Py_UNICODE_IS_SURROGATE(data[endpos])) endpos++;`, codecs.h:326-327,
from the character after the first surrogate. -/
def surRunLen (l : List Nat) : Nat := (l.takeWhile isSurrogate).length

/-- `0xDC80 <= ch && ch <= 0xDCFF`, codecs.h:375. -/
def escapable (c : Nat) : Bool := decide (0xDC80 ≤ c) && decide (c ≤ 0xDCFF)

/-- The size `backslashreplace` adds for `ch`, unicodeobject.c:779-787. -/
def bsIncr (ch : Nat) : Nat := if ch < 0x100 then 2 + 2 else if ch < 0x10000 then 2 + 4 else 2 + 8

/-- The size `xmlcharrefreplace` adds for `ch`, unicodeobject.c:846-862. -/
def xmlIncr (ch : Nat) : Nat :=
  if ch < 10 then 2 + 1 + 1 else if ch < 100 then 2 + 2 + 1 else if ch < 1000 then 2 + 3 + 1
  else if ch < 10000 then 2 + 4 + 1 else if ch < 100000 then 2 + 5 + 1
  else if ch < 1000000 then 2 + 6 + 1 else 2 + 7 + 1

/-- The `determine replacement size` loop of both helpers, with its overflow check,
unicodeobject.c:776-794 and :843-869. -/
def replSize (incr : Nat → Nat) : List Nat → Nat → Py Nat
  | [], size => .ok size
  | ch :: t, size =>
    if (size : Int) > ssizeMax - incr ch then
      .error (.overflowError "encoded result is too long for a Python string")
    else replSize incr t (size + incr ch)

/-- `backslashreplace` (unicodeobject.c:763-823) and `xmlcharrefreplace` (:830-891) on the run:
grow the writer by the computed size, then write each character's replacement (`\xhh`, `\uhhhh`,
`\Uhhhhhhhh` with `Py_hexdigits`; `&#%d;`). -/
def replWrite (incr : Nat → Nat) (gen : Nat → Bytes) (w : U8W) (run : List Nat) : Py U8W :=
  match replSize incr run 0 with
  | .error e => .error e
  | .ok n => .ok ((w.grow n).put (run.flatMap gen))

/-- The `for (i = 0; i < size;)` loop of `STRINGLIB(utf8_encoder)`, codecs.h:298-466, with any
handler. `i` is the index of the next character, `mcs` is `max_char_size`. -/
def u8EncLoop (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs : Nat) :
    Nat → List EncView → Nat → U8W → U8W × Py Unit
  | 0, _, _, w => (w, .error .modelFuel)
  | fuel + 1, hist, i, w =>
    match input.drop i with
    | [] => (w, .ok ())
    | ch :: rest =>
      if !isSurrogate ch then
        u8EncLoop H nameOf input mcs fuel hist (i + 1) (w.put (utf8EncodeChar ch))
      else
        let startpos := i
        let endpos := i + 1 + surRunLen rest
        let run := (input.drop startpos).take (endpos - startpos)
        -- the `default:` branch, codecs.h:386-436, from `startpos`
        let viaHandler (startpos : Nat) (w : U8W) : U8W × Py Unit :=
          match encHandlerStep H nameOf "utf-8" .utf8 "surrogates not allowed" input hist
              startpos endpos with
          | .error e => (w, .error e)
          | .ok (hist', rep, newpos) =>
            let w := if newpos < startpos then w.grow (mcs * (startpos - newpos))
              else w.shrink (mcs * (newpos - startpos))
            match rep with
            | .bytes b => u8EncLoop H nameOf input mcs fuel hist' newpos ((w.grow b.length).put b)
            | .str r =>
              if r.all (· < 128) then
                u8EncLoop H nameOf input mcs fuel hist' newpos ((w.grow r.length).put r)
              else (w, .error (encodeError "utf-8" input startpos endpos "surrogates not allowed"))
        match H with
        | .std .replace =>
          u8EncLoop H nameOf input mcs fuel hist endpos (w.put (List.replicate (endpos - startpos) 63))
        | .std .ignore => u8EncLoop H nameOf input mcs fuel hist endpos w
        | .std .surrogatepass =>
          u8EncLoop H nameOf input mcs fuel hist endpos (w.put (run.flatMap (surrogatePassBytes .utf8)))
        | .std .backslashreplace =>
          match replWrite bsIncr escapeEncodeChar (w.shrink (mcs * (endpos - startpos))) run with
          | .error e => (w, .error e)
          | .ok w' => u8EncLoop H nameOf input mcs fuel hist endpos w'
        | .std .xmlcharrefreplace =>
          match replWrite xmlIncr xmlRef (w.shrink (mcs * (endpos - startpos))) run with
          | .error e => (w, .error e)
          | .ok w' => u8EncLoop H nameOf input mcs fuel hist endpos w'
        | .std .surrogateescape =>
          let k := (run.takeWhile escapable).length
          let w := w.put ((run.take k).map (· % 256))
          if startpos + k ≥ endpos then u8EncLoop H nameOf input mcs fuel hist endpos w
          else viaHandler (startpos + k) w
        | _ => viaHandler startpos w

/-- `STRINGLIB(utf8_encoder)`, codecs.h:258-482: the size check, the writer of
`size * max_char_size` bytes, and the loop. -/
def utf8Encoder (s : Str) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) : U8W × Py Unit :=
  let mcs := mcsOf (canonicalKind s)
  if (s.length : Int) > ssizeMax / mcs then ({ out := [], size := 0 }, .error wideMemoryError)
  else u8EncLoop H nameOf s mcs fuel [] 0 { out := [], size := ((mcs * s.length : Nat) : Int) }

/-- `PyBytesWriter_FinishWithPointer(writer, end)`, bytesobject.c:3933-3937 and :3877-3880. -/
def u8Finish (w : U8W) : Py Unit → Py Bytes
  | .error e => .error e
  | .ok () =>
    if (w.out.length : Int) ≤ w.size then .ok w.out
    else .error (.valueError "size larger than allocated size")

/-- `unicode_fill_utf8`, unicodeobject.c:5785-5833: the strict encoder, and the bytes from the
writer's start to `end` copied into the cache. -/
def unicodeFillUtf8 (s : Str) : Py Bytes :=
  let r := utf8Encoder s (.std .strict) (fun _ => none) (s.length + 1)
  match r.2 with
  | .error e => .error e
  | .ok () => .ok r.1.out

/-- `PyUnicode_UTF8(unicode)`, unicodeobject.c:118-127: the characters of a compact ASCII string;
otherwise the cache, which only `unicode_fill_utf8` sets, and only when it succeeds (`filled` says
whether `unicode_ensure_utf8` has run on the object). -/
def utf8CacheOf (s : Str) (filled : Bool) : Option Bytes :=
  if canonicalKind s = .ascii then some s
  else if filled then
    match unicodeFillUtf8 s with
    | .ok b => some b
    | .error _ => none
  else none

/-- The `PyObject *unicode` of `unicode_encode_utf8`: a `str` and whether its UTF-8 cache has been
asked for, or any other object (the C API takes any object). -/
inductive U8Arg where
  | str (s : Str) (filled : Bool)
  | nonStr

/-- `unicode_encode_utf8`, unicodeobject.c:5739-5782. -/
def unicodeEncodeUtf8 (a : U8Arg) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) : Py Bytes :=
  match a with
  | .nonStr => .error badArgument
  | .str s filled =>
    match utf8CacheOf s filled with
    | some b => .ok b
    | none =>
      let r := utf8Encoder s H nameOf fuel
      u8Finish r.1 r.2

/-- `_PyUnicode_AsUTF8String`, unicodeobject.c:5836-5839 (`str.encode('utf-8', errors)`). -/
def asUtf8StringErr (a : U8Arg) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) : Py Bytes :=
  unicodeEncodeUtf8 a H nameOf fuel

/-- `PyUnicode_AsUTF8String`, unicodeobject.c:5843-5846: `errors` NULL, so strict. -/
def asUtf8String (a : U8Arg) (fuel : Nat) : Py Bytes :=
  asUtf8StringErr a (.std .strict) (fun _ => none) fuel

/-! ## `_Py_EncodeUTF8Ex` -/

/-- What `_Py_EncodeUTF8Ex` returns: 0 and the NUL-terminated bytes, -2 and the position, -1, or
-3 for a handler it does not take. -/
inductive U8ExResult where
  | ok (b : Bytes)
  | encodingError (pos : Nat)
  | noMemory
  | badHandler
  deriving Repr, DecidableEq

/-- The `for (i = 0; i < len; )` loop of `_Py_EncodeUTF8Ex`, unicodeobject.c:5648-5697, on a
`wchar_t` of 32 bits (the `sizeof(wchar_t) == 2` pairing of :5652-5659 is for Windows). -/
def u8ExLoop (se sp : Bool) : Nat → List Nat → Bytes → U8ExResult
  | _, [], out => .ok (out ++ [0])
  | i, ch :: t, out =>
    if ch < 0x80 then u8ExLoop se sp (i + 1) t (out ++ [ch])
    else if ch < 0x0800 then u8ExLoop se sp (i + 1) t (out ++ [0xc0 ||| (ch >>> 6), 0x80 ||| (ch &&& 0x3f)])
    else if isSurrogate ch && !sp then
      if !se || !escapable ch then .encodingError i
      else u8ExLoop se sp (i + 1) t (out ++ [ch &&& 0xff])
    else if ch < 0x10000 then
      u8ExLoop se sp (i + 1) t
        (out ++ [0xe0 ||| (ch >>> 12), 0x80 ||| ((ch >>> 6) &&& 0x3f), 0x80 ||| (ch &&& 0x3f)])
    else
      u8ExLoop se sp (i + 1) t
        (out ++ [0xf0 ||| (ch >>> 18), 0x80 ||| ((ch >>> 12) &&& 0x3f),
          0x80 ||| ((ch >>> 6) &&& 0x3f), 0x80 ||| (ch &&& 0x3f)])

/-- `_Py_EncodeUTF8Ex`, unicodeobject.c:5607-5728. `text` is the `wchar_t` array up to and
including whatever follows its terminating NUL: `wcslen` stops at the first 0. -/
def pyEncodeUtf8Ex (text : List Nat) (h : ErrHandler) : U8ExResult :=
  let len := (text.takeWhile (· != 0)).length
  match h with
  | .strict | .surrogateescape | .surrogatepass =>
    if (len : Int) > ssizeMax / 4 - 1 then .noMemory
    else u8ExLoop (h == .surrogateescape) (h == .surrogatepass) 0 (text.takeWhile (· != 0)) []
  | _ => .badHandler

end PyLean.UnicodeObj
