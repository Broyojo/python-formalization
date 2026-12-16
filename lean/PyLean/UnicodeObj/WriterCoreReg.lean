import PyLean.Registry
import PyLean.UnicodeObj.WriterCoreWrong

/-! Registry entries of the private `_PyUnicodeWriter`, Objects/unicode_writer.c:66-616
(`WriterCore`). Each property is over any linking of the bodies; `WriterCoreWrong` puts wrong
bodies in their place and shows the property false for each. -/

namespace PyLean.UnicodeObj

open PyLean.Registry

def writerCoreEntries : List Entry := [
  { id := "unicodeobj-writer-core-sim", pyFile := "Objects/unicode_writer.c"
    pyFns := ["_PyUnicodeWriter_Update", "_PyUnicodeWriter_Init", "PyUnicodeWriter_Create",
      "_PyUnicodeWriter_InitWithBuffer", "_PyUnicodeWriter_PrepareInternal",
      "_PyUnicodeWriter_PrepareKindInternal", "_PyUnicodeWriter_WriteStr",
      "_PyUnicodeWriter_WriteASCIIString", "_PyUnicodeWriter_WriteLatin1String",
      "_PyUnicodeWriter_Finish"]
    statement := "For every allocator outcome, every start (Init, Create, InitWithBuffer) and every script of Prepare, PrepareKind, WriteChar, WriteStr, WriteSubstring, WriteASCIIString, WriteLatin1String and the overallocate/min_length assignments within their preconditions: each call returns 0 or raises MemoryError having written nothing, and _PyUnicodeWriter_Finish raises MemoryError or returns the concatenation of what the successful calls wrote, with the kind the writer's maxchar gives it (Finish does not narrow); from a start with no wide buffer and with only writes, that kind is the canonical one."
    source := "invariant: _PyUnicode_CheckConsistency; implementation against itself: the writer against its own text"
    status := .proven, prop := ``WCore.RealCoreSim, thm := some ``WCore.realCoreSim_proven
    notes := "Wrong bodies rejected (WriterCoreWrong): WriteStr without the buffer==NULL check, without the pos advance, with maxchar 127; WriteASCIIString with -1 as 0, maxchar 255, no pos advance on the readonly path; WriteLatin1String with maxchar 127, 255, one byte short; Finish without the resize, without _PyUnicode_Result, narrowing." },
  { id := "unicodeobj-writer-core-prepare", pyFile := "Objects/unicode_writer.c"
    pyFns := ["_PyUnicodeWriter_PrepareInternal", "_PyUnicodeWriter_Update"]
    statement := "On every reachable writer, _PyUnicodeWriter_PrepareInternal(writer, n, maxchar) with length > PY_SSIZE_T_MAX - pos raises MemoryError (not OverflowError) and leaves the writer unchanged; otherwise it raises MemoryError leaving the writer unchanged, or returns 0 with the text and pos kept, readonly cleared, size exactly max(min_length, newlen + newlen/4 if overallocate and that fits, else newlen) when it grows, maxchar max(old, limit of max(maxchar, min_char)) unless the buffer is the empty singleton, and kind that of maxchar."
    source := "implementation against itself: unicode_writer.c:173-232 against its callers' use of size, kind and data"
    status := .proven, prop := ``WCore.RealCorePrepare, thm := some ``WCore.realCorePrepare_proven
    notes := "Wrong bodies rejected: Update without the readonly branch, without maxchar, with size-1; PrepareInternal without the overflow check (pos+length wraps), raising OverflowError, overallocating by 1/2, without the readonly check, without the copy, ignoring min_length." },
  { id := "unicodeobj-writer-core-preparekind", pyFile := "Objects/unicode_writer.c"
    pyFns := ["_PyUnicodeWriter_PrepareKindInternal", "_PyUnicodeWriter_PrepareInternal",
      "_PyUnicodeWriter_Update"]
    statement := "On every reachable writer, _PyUnicodeWriter_PrepareKindInternal(writer, kind) for kind 1, 2 or 4 raises MemoryError leaving the writer unchanged, or returns 0 with the text kept, readonly cleared and, unless the buffer is the empty singleton (size 0), kind at least the one asked for and maxchar max(old, 0xff / 0xffff / 0x10ffff)."
    source := "implementation against itself: unicode_writer.c:238-256 against the _PyUnicodeWriter_PrepareKind macro's callers"
    status := .proven, prop := ``WCore.RealCorePrepareKind, thm := some ``WCore.realCorePrepareKind_proven
    notes := "Size 0 is excluded: on a writer with nothing written and min_length 0, PrepareKind gets the empty singleton (kind 1) and does not widen; no CPython caller does this. Wrong bodies rejected: maxchar 0x7f for kind 1, 0xff for kind 2, 0xffff for kind 4." },
  { id := "unicodeobj-writer-core-init", pyFile := "Objects/unicode_writer.c"
    pyFns := ["_PyUnicodeWriter_Init", "_PyUnicodeWriter_PrepareInternal", "_PyUnicodeWriter_Update"]
    statement := "_PyUnicodeWriter_Init leaves no buffer, pos, size, kind, maxchar and min_length 0, min_char 127, overallocate and readonly 0; after it, _PyUnicodeWriter_PrepareInternal(writer, n, maxchar) with n > 0 raises MemoryError or allocates exactly n characters at pos 0, writable, with maxchar the limit of maxchar's kind; and _PyUnicodeWriter_WriteStr of a non-empty str returns 0 and Finish returns that very str."
    source := "implementation against itself: unicode_writer.c:90-101 (no overallocation, no min_length) against :181-194"
    status := .proven, prop := ``WCore.RealCoreInit, thm := some ``WCore.realCoreInit_proven
    notes := "Wrong bodies rejected: Init with overallocate 1, min_length 5, readonly 1, the buffer set to the empty singleton, kind 1." },
  { id := "unicodeobj-writer-core-share", pyFile := "Objects/unicode_writer.c"
    pyFns := ["_PyUnicodeWriter_WriteStr", "_PyUnicodeWriter_Finish", "_PyUnicodeWriter_Update",
      "_PyUnicodeWriter_PrepareInternal"]
    statement := "On every reachable writer with no buffer, _PyUnicodeWriter_WriteStr of a non-empty str returns 0, Finish returns that very str and a successful PrepareKind(1) leaves the writer not readonly (Update sets kind 0 on a readonly writer, :78) when overallocate is 0; when it is 1 the writer is not readonly afterwards."
    source := "implementation against itself: unicode_writer.c:292-299 and 599-602"
    status := .proven, prop := ``WCore.RealCoreShare, thm := some ``WCore.realCoreShare_proven
    notes := "Wrong bodies rejected: WriteStr without the !overallocate check; Update whose readonly branch keeps the str's kind instead of 0 (:78), so PrepareKind(1) does not copy. Copy-on-write of the shared str is in unicodeobj-writer-core-prepare (readonly cleared, text kept)." },
  { id := "unicodeobj-writer-core-create", pyFile := "Objects/unicode_writer.c"
    pyFns := ["PyUnicodeWriter_Create", "_PyUnicodeWriter_PrepareInternal", "_PyUnicodeWriter_Update"]
    statement := "PyUnicodeWriter_Create(length) raises ValueError('length must be positive') for length < 0, MemoryError when the writer cannot be allocated, and otherwise MemoryError or a writer with overallocate 1, nothing written, size exactly length, min_length 0, writable, and maxchar 127 when length > 0."
    source := "Doc/c-api/unicode.rst: PyUnicodeWriter_Create; implementation against itself: unicode_writer.c:104-132"
    status := .proven, prop := ``WCore.RealCoreCreate, thm := some ``WCore.realCoreCreate_proven
    notes := "Wrong bodies rejected: Create without overallocate = 1, without the length < 0 check, setting overallocate before the first Prepare." },
  { id := "unicodeobj-writer-core-initbuffer", pyFile := "Objects/unicode_writer.c"
    pyFns := ["_PyUnicodeWriter_InitWithBuffer", "_PyUnicodeWriter_Update"]
    statement := "_PyUnicodeWriter_InitWithBuffer(writer, buffer) on a new str leaves the writer holding it, writable, at pos 0, with size and min_length its length, kind and maxchar its own, overallocate 0 and min_char 0."
    source := "implementation against itself: unicode_writer.c:146-156; its caller PyUnicode_DecodeASCII (unicodeobject.c:7481-7483) is in the difftest"
    status := .proven, prop := ``WCore.RealCoreInitBuffer, thm := some ``WCore.realCoreInitBuffer_proven
    notes := "Its behaviour as a start is also in unicodeobj-writer-core-sim (Start.buffer) and through its caller in unicodeobj-writer-core-decodeascii. Wrong bodies rejected: no min_length, readonly 1, size 0." },
  { id := "unicodeobj-writer-core-succeed", pyFile := "Objects/unicode_writer.c"
    pyFns := ["_PyUnicodeWriter_Update", "_PyUnicodeWriter_Init", "PyUnicodeWriter_Create",
      "_PyUnicodeWriter_InitWithBuffer", "_PyUnicodeWriter_PrepareInternal",
      "_PyUnicodeWriter_PrepareKindInternal", "_PyUnicodeWriter_WriteStr",
      "_PyUnicodeWriter_WriteASCIIString", "_PyUnicodeWriter_WriteLatin1String",
      "_PyUnicodeWriter_Finish"]
    statement := "With an allocator that never fails, and pos, size, min_length and the requested length at most 2**58: PyUnicodeWriter_Create(length >= 0) returns a writer; on every reachable writer PrepareInternal, PrepareKindInternal(1, 2 or 4) and each write (WriteChar, WriteStr, WriteSubstring, WriteASCIIString, WriteLatin1String) within its preconditions return 0; and Finish returns a str. So MemoryError comes only from the allocator, and with unicodeobj-writer-core-sim the result is then the exact text."
    source := "invariant: no MemoryError without an allocation failure; implementation against itself"
    status := .proven, prop := ``WCore.RealCoreSucceed, thm := some ``WCore.realCoreSucceed_proven
    notes := "The 2**58 bound keeps every request below PyUnicode_New's limit (PY_SSIZE_T_MAX - struct)/4 - 1, so a MemoryError there is the allocator's. Wrong bodies rejected: PrepareInternal, PrepareKindInternal, WriteStr (non-shared path), WriteASCIIString, WriteLatin1String, Finish (non-readonly path) and Create each raising MemoryError unconditionally." },
  { id := "unicodeobj-writer-core-decodeascii", pyFile := "Objects/unicode_writer.c"
    pyFns := ["_PyUnicodeWriter_InitWithBuffer", "_PyUnicodeWriter_Update",
      "_PyUnicodeWriter_PrepareKindInternal", "_PyUnicodeWriter_PrepareInternal",
      "_PyUnicodeWriter_Finish"]
    statement := "PyUnicode_DecodeASCII (unicodeobject.c:7452-7549) hands its str to the writer with _PyUnicodeWriter_InitWithBuffer, then writes through the cached kind and data, with PrepareKind(2) before a replacement. For errors 'replace', 'surrogateescape' and 'ignore', any bytes of length at most 2**58 and any allocator, it raises MemoryError or returns the decoding (ASCII bytes kept, others dropped, U+FFFD or 0xDC00+byte) with the canonical kind; with an allocator that never fails it returns the decoding."
    source := "implementation against itself: bytes.decode('ascii', errors) against its definition; unicode_writer.c:146-156 against its caller unicodeobject.c:7481-7521"
    status := .proven, prop := ``WCore.RealCoreDecodeAscii, thm := some ``WCore.realCoreDecodeAscii_proven
    notes := "Only the writer's side is credited; PyUnicode_DecodeASCII's own row is not listed. The strict handler and handlers that call back into Python are not modelled here. min_length = size (:154) is observable through this caller only when size is 0 after the copy. Wrong InitWithBuffer bodies rejected: readonly 1 (Update gives kind 0, size 0), no Update (kind 0), size 0 with no min_length (PrepareKind(2) allocates the empty str)." }
]

end PyLean.UnicodeObj
