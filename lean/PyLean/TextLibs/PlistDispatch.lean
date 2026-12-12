import PyLean.TextLibs.PlistTotal
import PyLean.TextLibs.PlistWrite

/-!
Whole-body theorems for `load` (:894-913) and `dump` (:929-939) of `Lib/plistlib.py`, CPython
3.15.2, on the models `loadR` (`PlistModel.lean`) and `dumpR` (`PlistWrite.lean`): every `fmt`
(`None`, `FMT_XML`, `FMT_BINARY`, any other hashable object, an unhashable one), every frame
count, any buffer, and the parsers and writers as they are called. The XML parser and writer are
parameters there (the XML reader is `PlistXmlRead.lean`, the XML writer `PlistXmlWrite.lean`).
Scope limits, as in those files: `fp` is a `BytesIO` at position 0 (load) or empty (dump);
`dict_type=dict`; an `fmt` equal to a format by its own `__eq__`/`__hash__` is not represented.
-/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs

/-- `load(fp, fmt=fmt, aware_datetime=aware)` (:894-913), with `r` frames: `fmt=None` reads the
32-byte header and picks the XML parser when `_is_fmt_xml` holds, else the binary one when
`_is_fmt_binary` holds, else `InvalidFileException()`; `FMT_XML` and `FMT_BINARY` pick their
parser (hashing the enum is a Python frame); any other hashable object is `KeyError(fmt)`; an
unhashable one raises the frozendict's `TypeError("cannot use '<type>' as a frozendict key
(<hash error>)")`, or its hash's other exception. The chosen parser is made (one frame) and
`parse(fp)` called with the frames left in `load`. -/
def LoadSpec : Prop :=
  ∀ (xml : XmlParse) (r : Nat) (buf : List Nat) (fmt : Fmt) (aware : Bool),
    loadR xml r buf fmt aware =
      match fmt with
      | .none =>
        if r < 2 then .error recErr
        else if isFmtXml (buf.take 32) then xml (r - 1) aware buf
        else if isFmtBinary (buf.take 32) then parseR (r - 1) aware buf
        else .error (.named "InvalidFileException" "Invalid file")
      | .xml => if r < 2 then .error recErr else xml (r - 1) aware buf
      | .binary => if r < 2 then .error recErr else parseR (r - 1) aware buf
      | .other rp => if r = 0 then .error recErr else .error (.keyError rp)
      | .badHash ty e =>
        if r = 0 then .error recErr
        else .error (if e.className = "TypeError"
          then .typeError s!"cannot use '{ty}' as a frozendict key ({e.message})" else e)

theorem loadSpec_proven : LoadSpec := by
  intro xml r buf fmt aware
  rcases r with _ | _ | r
  · cases fmt <;> rfl
  · cases fmt <;> rfl
  · cases fmt with
    | none =>
      simp only [loadR, call, bind, Except.bind, header_take, show ¬ (r + 1 + 1 < 2) by omega,
        if_false, Nat.add_sub_cancel]
      cases isFmtXml (buf.take 32) <;> cases isFmtBinary (buf.take 32) <;> rfl
    | _ => rfl

/-- `dump(value, fp, fmt=fmt, ...)` into a `BytesIO` (:929-939), with `r` frames:
`fmt not in _FORMATS` is `ValueError('Unsupported format: %r' % (fmt,))` for `None` and any
other hashable object, the frozendict's `TypeError` (or the hash's other exception) for an
unhashable one; `FMT_XML` makes `_PlistWriter` and `FMT_BINARY` makes `_BinaryPlistWriter` (its
`__init__` one frame) and calls `write(value)` with the frames left in `dump`. -/
def DumpSpec : Prop :=
  ∀ (xml : XmlWrite) (r : Nat) (H : WHeap) (root : Nat) (fmt : Fmt) (cfg : WCfg),
    dumpR xml r H root fmt cfg =
      match fmt with
      | .none => if r = 0 then .error recErr else .error (.valueError "Unsupported format: None")
      | .other rp => if r = 0 then .error recErr else .error (.valueError ("Unsupported format: " ++ rp))
      | .badHash ty e =>
        if r = 0 then .error recErr
        else .error (if e.className = "TypeError"
          then .typeError s!"cannot use '{ty}' as a frozendict key ({e.message})" else e)
      | .xml => if r < 2 then .error recErr else xml (r - 1) H cfg root
      | .binary => if r < 2 then .error recErr else binaryWriteR (r - 1) H cfg root

theorem dumpSpec_proven : DumpSpec := by
  intro xml r H root fmt cfg
  rcases r with _ | _ | r
  · cases fmt <;> rfl
  · cases fmt <;> rfl
  · have h2 : ¬ (r + 1 + 1 < 2) := by omega
    cases fmt with
    | xml => simp only [dumpR, call, bind, Except.bind, h2, if_false, Nat.add_sub_cancel]; rfl
    | binary => simp only [dumpR, call, bind, Except.bind, h2, if_false, Nat.add_sub_cancel]; rfl
    | _ => simp [dumpR, call, bind, Except.bind, frozendictKeyErr] <;> rfl

end PyLean.TextLibs.Plist
