import PyLean.Registry
import PyLean.Pickle.Diff
import PyLean.Pickle.PReduce
import PyLean.Pickle.PBatchProps
import PyLean.Pickle.SaveLongProps
import PyLean.Pickle.LongLineProps
import PyLean.Pickle.IntNarrow
import PyLean.Pickle.LongShortest
import PyLean.Pickle.TextRoundtrip
import PyLean.Pickle.OpenProps
import PyLean.Pickle.EncProps
import PyLean.Pickle.EncFrame
import PyLean.Pickle.EncRecProps
import PyLean.Pickle.CountedLong
import PyLean.Pickle.EncPins
import PyLean.Pickle.DecProps
import PyLean.Pickle.ToolsGen
import PyLean.Pickle.ToolsExact
import PyLean.Pickle.ToolsSteps
import PyLean.Pickle.ToolsDis
import PyLean.Pickle.ToolsOpt
import PyLean.Pickle.ToolsMain
import PyLean.Pickle.DecChunk
import PyLean.Pickle.DecTwins
import PyLean.Pickle.PAtomsMore
import PyLean.Pickle.UBuildProps
import PyLean.Pickle.PWhichProps
import PyLean.Pickle.PGlobalProps
import PyLean.Pickle.PGlobalTwins
import PyLean.Pickle.PutMend
import PyLean.Pickle.CW.Entries
import PyLean.Pickle.CW.UMemoEntries
import PyLean.Pickle.CU.Entries
import PyLean.CoreLibs.Cli.Files

/-!
`Lib/pickle.py` vs `Modules/_pickle.c`, CPython 3.15.2, on plain data: None,
bool, int, str, bytes, bytearray, tuple, list, dict, set and frozenset, under
protocols 0-5. Floats, custom classes, reduce and anything that runs code are
out of scope. The encoder mirrors (`EncRec.lean`) carry both recursion limits (C stack room,
Python frames) and the `protocol` and `buffer_callback` arguments; `fix_imports=False`, file
output, `fast` mode, `persistent_id`, `reducer_override` and subclasses are out of scope. The memo is modelled with object identity; cyclic objects are
difftested on the decoding side only.
-/

namespace PyLean.Pickle

open PyLean.Registry

/-- The difftest note shared by the entries over a user file and callbacks (`UModel.lean`). -/
def globDiffNote : String := "Difftest difftest/pickle_unp_diff.py, find_class group (30% of cases: find_class, load_global, load_stack_global, load_ext1/2/4, load_inst, load_obj, load_appends, load_additems, and load() over a byte stream of 1-8 opcodes with modelled handlers, unknown bytes, frames and truncation): a real audit hook, builtins.__import__ replaced by a scripted one that may install a module, fake modules in sys.modules, _compat_pickle tables, copyreg._extension_cache and _inverted_registry patched per case; objects whose __getattr__, __call__, append and __new__ (and classes, via a metaclass, and set subclasses with a scripted update) are scripted callbacks that log, may re-enter (load_mark, pop_mark, stack.pop(), self.stack = [], self.append = [].append, self.proto = 4 or 2, self.fix_imports = False or True) and return or raise (AttributeError, TypeError and subclasses included); objects whose __class__ is a scripted property, answering a set subclass or raising; names with '.', quotes and non-printable characters; result, stacks, sys.modules entries, extension cache, proto and every call compared: 3.15.2 seeds 1, 2, 3 each 17000/17000."

def unpDiffNote : String := "Difftest difftest/pickle_unp_diff.py (scripted file: exact, short, long and raising answers, a UnicodeDecodeError subclass; scripted callback (persistent_load, func, __new__, append, a registered codec's decoder, the buffers iterator) that logs, may run load_mark/pop_mark/stack.pop(), self.stack = [] or self.append = [].append, and returns or raises; self.append may start bound to a list other than self.stack; encodings and errors with NUL and lone surrogates; frame, stacks, the list self.append is bound to, memo, buffer and every call compared): 3.15.2 seeds 1, 2, 3 each 17000/17000. Scope: the file returns bytes and does not itself re-enter the unpickler; exceptions by class and message."

def pklDiffNote : String := "Difftest difftest/pickle_pkl_diff.py (a _Pickler subclass on a scripted file whose write logs, may re-enter on its first call: clear_memo(), fast = 1, proto = 4, framer.write(b'Z'), framer.commit_frame(force=True), framer.start_framing(), self.reducer_override = R2, objs[2].__class__ = O2, P.dispatch[O] = D, self.memo = {}, and raises at a chosen call; dump and commit_frame whose file raises, retried inside the except block (dump, or framer.write) and after it; frames of 0 to 70000 bytes; memo indexes up to 2**32; persistent_id, save_pers, reducer_override, dispatch_table.get, __reduce_ex__/__reduce__/__class__ lookups (AttributeError and a subclass, other exceptions), the reduction calls, str(pid), save, save_reduce and save_global scripted the same way; result, retry result, exception with __notes__, every write and call, frame (bytes and identity), memo, whether self.memo is the first dict and that dict's contents, proto and fast compared): 3.15.2 seeds 1, 2, 3 each 18000/18000. Scope: the file does not keep the memoryview past the call; self.write, self.framer and file_write are not rebound; self.memo is a dict; asserts run; classes by identity (_T is a parameter)."

def glbDiffNote : String := "Difftest difftest/pickle_glb_diff.py (ops init, top, glob, type, dumps, dump, main: protocol None, ints -3..7 and 2**64, bools, floats 2.5, -0.5, 5.5, 4.999, nan, inf, 0.0, 1.0, and a scripted object whose comparisons with 0, 1, 3, 5 and __int__ log and answer (int() up to 300) or raise; fix_imports True, False or a scripted object whose __bool__ logs, answers or raises; buffer_callback None or 9; files: BytesIO, no write, a write lookup raising RuntimeError or an AttributeError subclass; _save_toplevel_by_name over real _compat_pickle pairs and names with non-ASCII letters, lone surrogates and astral characters at protocols 0-4, into a file that logs and raises OSError or a UnicodeEncodeError subclass at a chosen write; save_global with scripted __qualname__/__name__ (str, None, AttributeError subclass, RuntimeError), pickle.whichmodule and self.save replaced by logging stubs (raising at a chosen call), the real _save_toplevel_by_name, copyreg._extension_registry codes 1, 255, 256, 65535, 65536, 2**31-1, 0, -1, 2**31, names with '.', '.__', '..', non-ASCII, protocols 0-5; save_type on the three singleton types, int and a class; pickle._dumps(None) and pickle._dump(None, file); pickle._main(args) for random lists over a, b, c, s, e, x, '-' (and _main() with sys.argv set) with pickle.open, pickle.load, pickle.sys and pprint.pprint replaced by stubs logging every argument (open's positional and keyword arguments by value, load and pprint by identity, sys and sys.stdin attribute reads by name), open answering a context manager whose __enter__ logs and answers a distinct handle (or raises) and whose __exit__ logs the exception class it receives (checking type and traceback against the exception) and suppresses for s, and the real argparse, its ArgumentParser.__init__, add_argument and parse_args wrapped to log their arguments by value; result or exception and every call and write compared): 3.15.2 seeds 1, 2, 3 each 17000/17000."

def entries : List Entry := [
  { id := "pickle-decode-encode-long", pyFile := "Lib/pickle.py"
    pyFns := ["encode_long", "decode_long"]
    statement := "decode_long(encode_long(x)) == x for every int x, through the trimmed two's-complement encoding at every byte boundary."
    source := "docstrings of encode_long and decode_long, Lib/pickle.py:372-420", status := .proven
    prop := ``DecodeEncodeLong, thm := some ``decodeEncodeLong_proven },
  { id := "pickle-encode-long-shortest", pyFile := "Lib/pickle.py"
    pyFns := ["encode_long", "decode_long"]
    statement := "encode_long(x) is the unique shortest byte string that decode_long maps to x, so encode_long is a bijection from ints onto the shortest encodings, including the sign-trimmed -(2**(8*j - 1))."
    source := "docstrings of encode_long and decode_long, Lib/pickle.py:372-420; LONG1/LONG4 in Lib/pickletools.py", status := .proven
    prop := ``EncodeLongShortest, thm := some ``encodeLongShortest_proven },
  { id := "pickle-load-counted-long", pyFile := "Modules/_pickle.c"
    pyFns := ["load_counted_long"]
    statement := "At any position of an unframed stream, LONG1 and LONG4 in the C unpickler: too few bytes for the count raise; a negative count raises UnpicklingError 'LONG pickle has negative byte count'; a zero count pushes 0 right after the count; too few bytes for the payload raise; otherwise the payload, read as a signed little-endian int, is pushed and the reader stands right after it."
    source := "LONG1/LONG4 format, Lib/pickletools.py:875-928; Modules/_pickle.c:5703-5734", status := .proven
    prop := ``CountedLongRead, thm := some ``countedLongRead_proven
    notes := "Frames are outside (frame_end is -1). The payload save_long writes is encode_long(x), which decode_long maps back to x (pickle-decode-encode-long)." },
  { id := "pickle-text-int-roundtrip", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_int", "_Unpickler.load_long", "load_int", "load_long"]
    statement := "For every int with at most 4300 decimal digits, the text lines I<x> and L<x>L (as protocol 0 writes them, and L<x>L at protocol 1 outside the 4-byte range) read back as the int x in both unpicklers, never as a bool."
    source := "pickle round trip, Doc/library/pickle.rst", status := .proven
    prop := ``TextIntRoundtrip, thm := some ``textIntRoundtrip_proven
    notes := "About the readers only; save_long is pinned by pickle-save-long-twins-sized. Past 4300 digits repr raises ValueError at dump time, in both twins." },
  { id := "pickle-save-long-twins", pyFile := "Modules/_pickle.c"
    pyFns := ["save_long"]
    statement := "For every int and protocol 0-5, the C and Python save_long produce the same bytes or the same exception."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``SaveLongTwinsAgree, thm := some ``saveLongTwinsAgree_refuted
    bug := some "pickle-c-long4-untrimmed-size"
    notes := "C checks the untrimmed byte count, so it refuses -(2**(8*(2**31-1)-1)), which Python encodes in LONG4." },
  { id := "pickle-save-long-same-outcome", pyFile := "Modules/_pickle.c"
    pyFns := ["save_long", "_Pickler.save_long", "encode_long"]
    statement := "For every int except -(2**(8*(2**31-1)-1)) and every protocol 0-5, the C and Python save_long both raise or return the same bytes."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``SaveLongSameOutcome, thm := some ``saveLongSameOutcome_proven
    notes := "The exclusion is the single counterexample of pickle-save-long-twins. Past the LONG4 limit both raise, with different classes." },
  { id := "pickle-save-long-twins-sized", pyFile := "Modules/_pickle.c"
    pyFns := ["save_long", "_Pickler.save_long", "encode_long"]
    statement := "For every int with bit_length/8 + 1 <= 0x7fffffff and every protocol 0-5, the C and Python save_long produce the same bytes, so they choose among BININT1, BININT2, BININT, LONG1, LONG4, INT and LONG identically at every boundary."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``SaveLongTwinsAgreeSized, thm := some ``saveLongTwinsAgreeSized_proven
    notes := "The hypothesis is exactly the C size check that the refuted property trips." },
  { id := "pickle-int-line-twins", pyFile := "Modules/_pickle.c"
    pyFns := ["load_int"]
    statement := "For every complete INT line, the C and Python unpicklers accept the same lines and return the same value, including int vs bool."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``IntLineTwins, thm := some ``intLineTwins_refuted
    bug := some "pickle-c-nul-in-text-args"
    notes := "I12\\0 is 12 in C and ValueError in Python. python/cpython#126996, open. The bool spellings of 3.14 are gone: load_int now tests for 00 and 01 as Python does." },
  { id := "pickle-int-line-twins-no-nul", pyFile := "Modules/_pickle.c"
    pyFns := ["load_int"]
    statement := "The same, for lines without NUL bytes."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``IntLineTwinsNoNul, thm := some ``intLineTwinsNoNul_refuted
    bug := some "pickle-c-int-digit-limit"
    notes := "5000 zeros and a 1 are 1 through strtol in C and over the digit limit in Python." },
  { id := "pickle-int-line-twins-narrow", pyFile := "Modules/_pickle.c"
    pyFns := ["load_int", "_Unpickler.load_int"]
    statement := "For every complete INT line that is not a line with NUL that C accepts, and not a line past the digit limit that C's strtol path accepts, the C strtol fast path, its PyLong_FromString fallback and Python's int() accept the same lines and return the same value, including the bools I00 and I01."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``IntLineTwinsPrecise, thm := some ``intLineTwinsPrecise_proven
    notes := "The hypotheses are exactly the two refutations above; lines both twins reject stay in the statement. Exception classes can differ (an empty line is UnpicklingError in C, ValueError in Python)." },
  { id := "pickle-long-line-twins", pyFile := "Modules/_pickle.c"
    pyFns := ["load_long"]
    statement := "For every complete LONG line, the C and Python unpicklers accept the same lines and return the same value."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``LongLineTwins, thm := some ``longLineTwins_refuted
    bug := some "pickle-c-nul-in-text-args"
    notes := "L5\\0 is 5 in C and ValueError in Python." },
  { id := "pickle-long-line-twins-no-nul", pyFile := "Modules/_pickle.c"
    pyFns := ["load_long", "_Unpickler.load_long"]
    statement := "For every complete LONG line, with or without the L suffix, except lines with NUL that C accepts, the C and Python unpicklers accept the same lines and return the same value."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``LongLineTwinsPrecise, thm := some ``longLineTwinsPrecise_proven
    notes := "The hypothesis is exactly the refuted case. Includes the 4300-digit limit, whitespace and underscores." },
  { id := "pickle-dumps-twins", pyFile := "Modules/_pickle.c"
    pyFns := ["_pickle_dumps_impl", "_dumps"]
    statement := "For every plain value, int protocol argument, C stack room and Python frame budget, pickle.dumps and pickle._dumps produce the same bytes or the same exception."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``DumpsTwinsAgreeR, thm := some ``dumpsTwinsAgreeR_refuted
    bug := some "pickle-protocol-long-overflow"
    notes := "protocol=-2**63-1 is OverflowError in C and the highest protocol in Python." },
  { id := "pickle-dumps-twins-long", pyFile := "Modules/_pickle.c"
    pyFns := ["_pickle_dumps_impl", "_dumps"]
    statement := "The same, for protocol arguments within C long."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``DumpsTwinsAgreeLongR, thm := some ``dumpsTwinsAgreeLongR_refuted
    bug := some "pickle-py-oversize-struct-error"
    notes := "bytes(2**32) at protocol 3: OverflowError in C, struct.error in Python." },
  { id := "pickle-dumps-twins-rec", pyFile := "Modules/_pickle.c"
    pyFns := ["save", "save_list", "_Pickler.save", "_Pickler.save_list", "_Pickler._batch_appends"]
    statement := "For every C stack room and Python frame budget, on the values and protocols of pickle-dumps-twins-narrow, pickle.dumps and pickle._dumps both raise or return the same bytes."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``DumpsTwinsRec, thm := some ``dumpsTwinsRec_refuted
    bug := some "pickle-twins-recursion-limit"
    notes := "Witness [[]] with 100 levels of room and 5 frames. At the default limit, lists 331 deep fail in pickle._dumps and pickle in C (probe); python/cpython#47369." },
  { id := "pickle-dumps-twins-narrow", pyFile := "Modules/_pickle.c"
    pyFns := ["save_none", "save_bool", "save_long", "_save_bytes_data", "_save_bytearray_data", "save_unicode", "write_unicode_binary", "memo_get", "_Pickler_Write", "_Pickler_CommitFrame", "_write_size64", "_Pickler_SetBufferCallback", "_Framer.__init__", "_Framer.start_framing", "_Framer.end_framing", "_Pickler.put", "_Pickler.get", "_Pickler.save_none", "_Pickler.save_bool", "_Pickler.save_long", "_Pickler._save_bytes_no_memo", "_Pickler._save_bytearray_no_memo", "encode_long"]
    statement := "With 4 * depth + 4 levels of C stack room and 10 * depth + 18 Python frames left where pickle._dumps is called (depth: the container nesting), for every plain value whose ints pass C's LONG4 size check, protocol None or an int within C long, and buffer_callback None or not, pickle.dumps and pickle._dumps both raise, or both return the same bytes: memoization, framing at protocol 4+, opcode choice, every batch size of list, dict and set, and the reduce paths for bytes, bytearray, set and frozenset included."
    source := "invariant: C accelerator vs pure-Python twin", status := .open
    prop := ``DumpsTwinsNarrow
    notes := "Open: false on a fresh interpreter, the default state, which persists after import pickle and other encodes. There the first protocol 0 str looks up the raw-unicode-escape codec in Python frames (encodings.search_function, importlib), so 'a' needs 15 frames, b'xy' 20 and bytearray(b'z') 25 against the bound of 18 (probe). Needs a codec-cache model in the Python mirror. The Lean theorem dumpsTwinsNarrow_proven holds of the model, which has no codec registry." },
  { id := "pickle-dumps-twins-norec", pyFile := "Modules/_pickle.c"
    pyFns := ["save_none", "save_bool", "save_long", "save_bytes", "_save_bytes_data", "_save_bytearray_data", "save_unicode", "write_unicode_binary", "memo_get", "_Pickler_Write", "_Pickler_CommitFrame", "_write_size64", "_Pickler_SetBufferCallback", "_Framer.__init__", "_Framer.start_framing", "_Framer.end_framing", "_Pickler.put", "_Pickler.get", "_Pickler.save_none", "_Pickler.save_bool", "_Pickler.save_long", "_Pickler._save_bytes_no_memo", "_Pickler._save_bytearray_no_memo", "encode_long"]
    statement := "For every C stack room and Python frame budget under which neither twin raises its RecursionError, nor the ValueError that replaces it when the key of the dict item being saved has an int past 4300 digits (the note 'item %R' / f'item {k!r}' formats repr(k), Modules/_pickle.c:3436-3579, Lib/pickle.py:1089-1111, Python/errors.c:1281-1292), on the values and protocols of pickle-dumps-twins-narrow, pickle.dumps and pickle._dumps both raise, or both return the same bytes."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``DumpsTwinsNoRec, thm := some ``dumpsTwinsNoRec_proven
    notes := "EncRecApprox.lean: every bounded encoder computes what its frames-free twin computes or raises its RecursionError, or the key-repr ValueError in its place (noteKey, in both twins; found by the difftest: pickle._dumps({<14285-bit int>: frozenset({(None, None, True, '')})}, 3) with 8-18 frames gives that ValueError, 7 or fewer RecursionError). No frame bound: on a fresh interpreter the Python twin's extra codec-lookup frames can only add RecursionErrors, which the hypothesis excludes." },
  { id := "pickle-dumps-protocol-float", pyFile := "Modules/_pickle.c"
    pyFns := ["_Pickler_SetProtocol", "_Pickler.__init__"]
    statement := "With the room and frames of pickle-dumps-twins-narrow, for every protocol object (None, int, float, or another type), pickle.dumps and pickle._dumps both raise or return the same bytes."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``DumpsTwinsProtocol, thm := some ``dumpsTwinsProtocol_refuted
    bug := some "pickle-protocol-float"
    notes := "pickle.dumps(None, 2.5) is TypeError (PyLong_AsLong); pickle._dumps(None, 2.5) is b'\\x80\\x02N.' (int(2.5))." },
  { id := "pickle-atoms-exact", pyFile := "Modules/_pickle.c"
    pyFns := ["save_none", "save_bool", "_Pickler_SetBufferCallback", "_Pickler.save_none", "_Pickler.save_bool",
      "_Framer.__init__", "_Framer.start_framing", "_Framer.end_framing"]
    statement := "For protocols 0-5, buffer_callback None or not, every C stack room of 4 levels and up and every budget of 18 frames and up: pickle.dumps and pickle._dumps of None, True and False raise ValueError 'buffer_callback needs protocol >= 5' with a callback below protocol 5, and otherwise return PROTO p from protocol 2, then N, NEWTRUE/NEWFALSE from protocol 2 or I01/I00 lines below, then STOP, with no FRAME (the frame holds under 4 bytes)."
    source := "pickle stream format, Lib/pickletools.py (NONE, NEWTRUE, NEWFALSE, INT, PROTO, FRAME); Doc/library/pickle.rst (buffer_callback)", status := .proven
    prop := ``AtomsExact, thm := some ``atomsExact_proven },
  { id := "pickle-memo-ops-exact", pyFile := "Modules/_pickle.c"
    pyFns := ["memo_get", "_Pickler.put", "_Pickler.get"]
    statement := "For every protocol and memo index, both picklers' PUT and GET opcodes: MEMOIZE from protocol 4 (PUT); text PUT/GET with the decimal index at protocol 0; BINPUT/BINGET with the index byte below 256; LONG_BINPUT/LONG_BINGET with a 4-byte field that reads back as the index below 2**32; an error from 2**32."
    source := "pickle stream format, Lib/pickletools.py (PUT, BINPUT, LONG_BINPUT, GET, BINGET, LONG_BINGET, MEMOIZE)", status := .proven
    prop := ``MemoOpsExact, thm := some ``memoOpsExact_proven
    notes := "memo_put is not claimed (its fast-mode return is not modelled)." },
  { id := "pickle-bytes-classes", pyFile := "Modules/_pickle.c"
    pyFns := ["_save_bytes_data", "_Pickler._save_bytes_no_memo", "_write_size64"]
    statement := "For every bytes payload and protocol 3 and up, both picklers write SHORT_BINBYTES with a 1-byte length to 255 bytes, BINBYTES with a 4-byte length below 2**32, BINBYTES8 with an 8-byte length from protocol 4 (each length field reads back as the size), and raise at protocol 3 from 2**32; payloads of 64 KiB and up bypass the frame."
    source := "pickle stream format, Lib/pickletools.py (SHORT_BINBYTES, BINBYTES, BINBYTES8); PEP 3154", status := .proven
    prop := ``BytesClassesBoth, thm := some ``bytesClassesBoth_proven },
  { id := "pickle-str-classes", pyFile := "Modules/_pickle.c"
    pyFns := ["write_unicode_binary", "save_unicode", "_write_size64"]
    statement := "For every UTF-8 payload and protocol 1 and up, both picklers write SHORT_BINUNICODE with a 1-byte length to 255 bytes from protocol 4, BINUNICODE with a 4-byte length below 2**32, BINUNICODE8 with an 8-byte length from protocol 4 (each reads back as the size), and raise below protocol 4 from 2**32; at protocol 0 C writes UNICODE, the raw-unicode-escape text and a newline."
    source := "pickle stream format, Lib/pickletools.py (SHORT_BINUNICODE, BINUNICODE, BINUNICODE8, UNICODE)", status := .proven
    prop := ``StrClassesBoth, thm := some ``strClassesBoth_proven
    notes := "The escape text itself is the shared cRawUnicodeEscape (raw_unicode_escape is not claimed). Python's protocol 0 line is not claimed: its raw-unicode-escape codec lookup runs Python frames until cached, which the model does not have." },
  { id := "pickle-bytearray-exact", pyFile := "Modules/_pickle.c"
    pyFns := ["_save_bytearray_data", "_Pickler._save_bytearray_no_memo", "_write_size64"]
    statement := "For every bytearray payload at protocol 5, both picklers write BYTEARRAY8 with an 8-byte length that reads back as the size, outside the frame from 64 KiB."
    source := "pickle stream format, Lib/pickletools.py (BYTEARRAY8); PEP 574", status := .proven
    prop := ``BytearrayExact, thm := some ``bytearrayExact_proven },
  { id := "pickle-bytearray-obj-exact", pyFile := "Modules/_pickle.c"
    pyFns := ["_save_bytearray_data", "_write_size64"]
    statement := "C save() on a bytearray not yet in the memo, protocol 5, any payload and stack room of a level or more: the opcode boundary, BYTEARRAY8 with an 8-byte length that reads back as the size and the payload (outside the frame from 64 KiB), MEMOIZE, and the bytearray memoized under the next index."
    source := "pickle stream format, Lib/pickletools.py (BYTEARRAY8, MEMOIZE); PEP 574", status := .proven
    prop := ``BytearrayObjExact, thm := some ``bytearrayObjExact_proven },
  { id := "pickle-frames-exact", pyFile := "Modules/_pickle.c"
    pyFns := ["_Pickler_CommitFrame", "_Pickler_Write", "_write_size64", "_Framer.__init__",
      "_Framer.start_framing", "_Framer.end_framing"]
    statement := "Both framers between start and finish: a frame of at least 4 bytes is written as FRAME with an 8-byte length that reads back as its size, a shorter one bare; at an opcode boundary a frame of 64 KiB or more is committed and a new one opened, a smaller one is continued."
    source := "PEP 3154 (FRAME); Lib/pickletools.py", status := .proven
    prop := ``FramesExact, thm := some ``framesExact_proven
    notes := "The C clauses follow from the FR invariant of EncFrame.lean (cFrame_py)." },
  { id := "pickle-dumps-twins-exact-sized", pyFile := "Modules/_pickle.c"
    pyFns := ["_pickle_dumps_impl", "_dumps"]
    statement := "With no str or bytes payload over 4 GiB below protocol 4, and fewer than 2**32 memoized objects, pickle.dumps and pickle._dumps produce the same bytes or the same exception, class and message."
    source := "invariant: C accelerator vs pure-Python twin", status := .open
    prop := ``DumpsTwinsExactSized
    notes := "Open: EncSim's Out relation forgets the exception. Needs the simulation redone with equal exceptions and SizeOk threaded through every lemma. The only exceptions left are the repr digit limit, which is equal in both twins." },
  { id := "pickle-roundtrip", pyFile := "Lib/pickle.py"
    pyFns := ["_dumps", "_loads", "_pickle_dumps_impl", "_pickle_loads_impl"]
    statement := "For every well-formed plain value (hashable distinct keys and set elements, consistent ids, valid code points), every protocol 0-5 and every pairing of the two picklers and two unpicklers, loads(dumps(x, p)) is x with structure and type preserved, whenever dumps returns."
    source := "Doc/library/pickle.rst; invariant", status := .open
    prop := ``RoundTrip
    notes := "Open: needs a compiler-correctness proof over the memo, the heap (lists are memoized before their items are appended) and frames. Difftest evidence only; the integer and text-line cases are proven separately." },
  { id := "pickle-loads-twins-exact", pyFile := "Modules/_pickle.c"
    pyFns := ["_pickle_loads_impl", "_loads"]
    statement := "On every data-only stream, pickle.loads and pickle._loads raise the same exception class."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``LoadsTwinsExact, thm := some ``loadsTwinsExact_refuted
    bug := some "pickle-py-unpickler-raw-exceptions"
    notes := "POP on an empty stack: UnpicklingError in C, IndexError in Python. Allowed by the docs." },
  { id := "pickle-loads-twins-accept", pyFile := "Modules/_pickle.c"
    pyFns := ["_pickle_loads_impl", "_loads"]
    statement := "pickle.loads and pickle._loads accept the same data-only streams and return equal objects."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``LoadsTwinsAccept, thm := some ``loadsTwinsAccept_refuted
    bug := some "pickle-c-nul-in-text-args"
    notes := "I12\\0 as a whole stream. An empty APPENDS or ADDITEMS on the wrong target no longer differs: do_append and load_additems look the method up as Python does. The other text-opcode and memo divergences have their own entries." },
  { id := "pickle-memoize-twins", pyFile := "Modules/_pickle.c"
    pyFns := []
    statement := "After any BINPUT, MEMOIZE stores under the number of elements in the memo in both unpicklers, so a following BINGET finds the same object or fails in both."
    source := "Lib/pickletools.py:1874-1875 (MEMOIZE); invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``MemoizeTwins, thm := some ``memoizeTwins_refuted
    bug := some "pickle-c-memo-dict-unsynced"
    notes := "BINPUT 200 sends the key to memo_dict without counting it, so MEMOIZE writes index 0 in C and index 1 in Python: new in 3.15." },
  { id := "pickle-loads-twins-narrow", pyFile := "Modules/_pickle.c"
    pyFns := ["_pickle_loads_impl", "_loads"]
    statement := "On every data-only stream whose run meets none of the divergences on record (the INT digit limit, NUL in text arguments, PUT index above sys.maxsize, a PUT index that C may keep in memo_dict, a payload of at least 1 MiB that overruns its frame), pickle.loads and pickle._loads both raise or return equal objects."
    source := "invariant: C accelerator vs pure-Python twin", status := .open
    prop := ``LoadsTwinsNarrow
    notes := "Open: the readers and most handlers now run in step (pickle-reader-twins, pickle-load-*-twins). Still missing: INT, LONG, FLOAT, BINFLOAT, GET, PUT, the BINBYTES family and FRAME under the hazards, the dispatch over the tables, and the loop with HazFree." },
  { id := "pickle-load-const-twins", pyFile := "Modules/_pickle.c"
    pyFns := ["load_none", "load_bool", "load_empty_list", "load_empty_dict", "load_empty_set", "load_proto", "load_mark", "Pdata_push", "_Unpickler.load_none", "_Unpickler.load_true", "_Unpickler.load_false", "_Unpickler.load_empty_list", "_Unpickler.load_empty_dictionary", "_Unpickler.load_empty_set", "_Unpickler.load_proto", "_Unpickler.load_mark"]
    statement := "NONE, NEWTRUE, NEWFALSE, EMPTY_LIST, EMPTY_DICT, EMPTY_SET, PROTO and MARK: From every pair of related unpickler states (same input position and frame, stack, marks, memo, heap, protocol), the C handler and the Python handler both succeed into related states, or both raise with the same exception class or the one stated mapping (C UnpicklingError for Python's raw IndexError on an empty stack, a missing MARK or an odd item list: pickle-loads-twins-exact), or C raises a read error (input ran out: pickle-loads-trunc-class) while Python goes on with nothing left to read."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``HandConstTwins, thm := some ``handConstTwins_proven
    notes := "DecHand.lean, DecStack.lean. PROTO: both reject a byte above 5 (ValueError) and keep the byte otherwise; a wrong stored protocol breaks the relation." },
  { id := "pickle-load-binint-twins", pyFile := "Modules/_pickle.c"
    pyFns := ["load_binint", "load_binint1", "load_binint2", "load_binintx", "calc_binint", "_Unpickler.load_binint", "_Unpickler.load_binint1", "_Unpickler.load_binint2", "_Unpickler.load_long1", "_Unpickler.load_long4"]
    statement := "BININT, BININT1, BININT2, LONG1 and LONG4: From every pair of related unpickler states (same input position and frame, stack, marks, memo, heap, protocol), the C handler and the Python handler both succeed into related states, or both raise with the same exception class or the one stated mapping (C UnpicklingError for Python's raw IndexError on an empty stack, a missing MARK or an odd item list: pickle-loads-twins-exact), or C raises a read error (input ran out: pickle-loads-trunc-class) while Python goes on with nothing left to read."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``HandBinIntTwins, thm := some ``handBinIntTwins_proven
    notes := "calc_binint is signed for 4 bytes and unsigned for 1 and 2 (calcBinint_1/_2/_4); LONG1/LONG4 go through load_counted_long, already credited by pickle-load-counted-long." },
  { id := "pickle-load-text-twins", pyFile := "Modules/_pickle.c"
    pyFns := ["load_string", "load_counted_binstring", "load_counted_binunicode", "load_unicode", "_Unpickler.load_string", "_Unpickler.load_binstring", "_Unpickler.load_short_binstring", "_Unpickler.load_unicode", "_Unpickler.load_binunicode", "_Unpickler.load_short_binunicode", "_Unpickler.load_binunicode8"]
    statement := "STRING, BINSTRING, SHORT_BINSTRING, UNICODE, BINUNICODE, SHORT_BINUNICODE, and BINUNICODE8 with a length up to sys.maxsize (above it: pickle-load-binunicode8-class): From every pair of related unpickler states (same input position and frame, stack, marks, memo, heap, protocol), the C handler and the Python handler both succeed into related states, or both raise with the same exception class or the one stated mapping (C UnpicklingError for Python's raw IndexError on an empty stack, a missing MARK or an odd item list: pickle-loads-twins-exact), or C raises a read error (input ran out: pickle-loads-trunc-class) while Python goes on with nothing left to read."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``HandTextTwins, thm := some ``handTextTwins_proven
    notes := "Over the shared decoders of the model (ASCII/strict, raw-unicode-escape, UTF-8 surrogatepass). The NUL-in-line divergence is in INT/LONG/GET/PUT, not here." },
  { id := "pickle-load-stack-twins", pyFile := "Modules/_pickle.c"
    pyFns := ["marker", "Pdata_pop", "Pdata_poptuple", "Pdata_poplist", "Pdata_stack_underflow", "load_pop", "load_pop_mark", "load_dup", "load_tuple", "load_counted_tuple", "load_list", "load_frozenset", "_Unpickler.pop_mark", "_Unpickler.load_pop", "_Unpickler.load_pop_mark", "_Unpickler.load_dup", "_Unpickler.load_tuple", "_Unpickler.load_empty_tuple", "_Unpickler.load_tuple1", "_Unpickler.load_tuple2", "_Unpickler.load_tuple3", "_Unpickler.load_list", "_Unpickler.load_frozenset"]
    statement := "POP, POP_MARK, DUP, TUPLE, EMPTY_TUPLE, TUPLE1-3, LIST and FROZENSET, including stack underflow against the fence and a missing MARK: From every pair of related unpickler states (same input position and frame, stack, marks, memo, heap, protocol), the C handler and the Python handler both succeed into related states, or both raise with the same exception class or the one stated mapping (C UnpicklingError for Python's raw IndexError on an empty stack, a missing MARK or an odd item list: pickle-loads-twins-exact), or C raises a read error (input ran out: pickle-loads-trunc-class) while Python goes on with nothing left to read."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``HandStackTwins, thm := some ``handStackTwins_proven
    notes := "C keeps one stack with a fence (Pdata, marks); Python keeps a stack and a metastack. DR relates them: C stack = Python stack ++ flattened metastack, marks = cumulative sizes." },
  { id := "pickle-load-fill-twins", pyFile := "Modules/_pickle.c"
    pyFns := ["do_append", "load_append", "load_appends", "do_setitems", "load_setitem", "load_setitems", "load_dict", "load_additems", "_Unpickler.load_append", "_Unpickler.load_appends", "_Unpickler.load_setitem", "_Unpickler.load_setitems", "_Unpickler.load_dict", "_Unpickler.load_additems"]
    statement := "APPEND, APPENDS, SETITEM and ADDITEMS on lists, bytearrays, dicts and sets, with underflow and targets lacking extend/append/add; SETITEMS and DICT on every state except an odd item list on which Python fails at a pair before the missing value (pickle-load-dict-odd-class, pickle-load-setitems-odd-class): From every pair of related unpickler states (same input position and frame, stack, marks, memo, heap, protocol), the C handler and the Python handler both succeed into related states, or both raise with the same exception class or the one stated mapping (C UnpicklingError for Python's raw IndexError on an empty stack, a missing MARK or an odd item list: pickle-loads-twins-exact), or C raises a read error (input ran out: pickle-loads-trunc-class) while Python goes on with nothing left to read."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``HandFillTwins, thm := some ``handFillTwins_proven
    notes := "do_append is called with Py_SIZE-1 by APPEND; the C list fast path and Python's extend agree on the modelled types (append_ext). A non-hashable key fails in both." },
  { id := "pickle-load-memo-twins", pyFile := "Modules/_pickle.c"
    pyFns := ["_Unpickler_MemoGet", "_Unpickler_MemoPut", "load_binget", "load_long_binget", "load_binput", "load_long_binput", "load_memoize", "_Unpickler.load_binget", "_Unpickler.load_long_binget", "_Unpickler.load_binput", "_Unpickler.load_long_binput", "_Unpickler.load_memoize"]
    statement := "BINGET, LONG_BINGET and MEMOIZE from all related states, and BINPUT/LONG_BINPUT whenever the key is below 32 or at most twice len(memo) (the keys C keeps in its array): From every pair of related unpickler states (same input position and frame, stack, marks, memo, heap, protocol), the C handler and the Python handler both succeed into related states, or both raise with the same exception class or the one stated mapping (C UnpicklingError for Python's raw IndexError on an empty stack, a missing MARK or an odd item list: pickle-loads-twins-exact), or C raises a read error (input ran out: pickle-loads-trunc-class) while Python goes on with nothing left to read."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``HandMemoTwins, thm := some ``handMemoTwins_proven
    notes := "The relation keeps memo_dict empty and every array key below memo_size (>= 32). The excluded keys go to memo_dict in C, which MEMOIZE ignores: pickle-memoize-twins, refuted. LONG_BINPUT's negative check is dead on 64-bit (calc_binsize of 4 bytes)." },
  { id := "pickle-load-global-twins", pyFile := "Modules/_pickle.c"
    pyFns := ["load_global", "load_stack_global", "load_reduce", "_Unpickler.load_global", "_Unpickler.load_stack_global", "_Unpickler.load_reduce"]
    statement := "GLOBAL, STACK_GLOBAL and REDUCE over the five modelled globals: From every pair of related unpickler states (same input position and frame, stack, marks, memo, heap, protocol), the C handler and the Python handler both succeed into related states, or both raise with the same exception class or the one stated mapping (C UnpicklingError for Python's raw IndexError on an empty stack, a missing MARK or an odd item list: pickle-loads-twins-exact), or C raises a read error (input ran out: pickle-loads-trunc-class) while Python goes on with nothing left to read."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``HandGlobTwins, thm := some ``handGlobTwins_proven
    notes := "C pops func where Python reads stack[-1] and overwrites it; same stack after. find_class and arbitrary globals are out of scope (Obj.lean findGlob), except an empty module name, ValueError('Empty module name') from __import__(''). load_global mirrors C's two len < 2 bad_readline checks (:6379-6380, :6386-6389) and both twins decode the module name before reading the second line (:6381, pickle.py:1665); where C's check fires Python fails in find_class, so the ReadErr exemption applies and the class difference is pickle-load-global-empty-class (refuted). Checked on 3.15.2: b'c\\xff\\n' is UnicodeDecodeError in both before the missing second line." },
  { id := "pickle-load-global-empty-class", pyFile := "Modules/_pickle.c"
    pyFns := ["load_global", "_Unpickler.load_global"]
    statement := "From related states, whenever both GLOBAL handlers raise, they raise the same exception class (or C UnpicklingError for Python IndexError)."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``GlobalExactClass, thm := some ``globalExactClass_refuted
    bug := some "pickle-c-global-empty-line"
    notes := "The input \\n\\n after GLOBAL (stream b'c\\n\\n.'): C's len < 2 check raises UnpicklingError('pickle data was truncated'), Python ValueError('Empty module name')." },
  { id := "pickle-calc-binsize", pyFile := "Modules/_pickle.c"
    pyFns := ["calc_binsize"]
    statement := "On 64-bit, for any byte string of at most 8 bytes, calc_binsize returns its little-endian unsigned value when that value is at most PY_SSIZE_T_MAX and -1 otherwise; it never returns -1 for at most 4 bytes, and for 8 bytes returns -1 exactly when the last byte is >= 0x80."
    source := "Modules/_pickle.c:5575-5600 (the nbytes > sizeof(size_t) loop is dead on 64-bit: callers pass 1, 4 or 8)"
    status := .proven, prop := ``CalcBinsizeRule, thm := some ``calcBinsizeRule_proven
    notes := "Wrong-function test: always -1, big-endian, or rejecting any 4-byte size with the high bit set fail. Checked on 3.15.2: BINBYTES8 with length 2**63-1 reaches the read (truncated), 2**63 is OverflowError." },
  { id := "pickle-load-binunicode8-class", pyFile := "Modules/_pickle.c"
    pyFns := ["load_counted_binunicode", "calc_binsize", "_Unpickler.load_binunicode8"]
    statement := "From related states, the BINUNICODE8 handlers of the two unpicklers raise the same exception class whenever both raise."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``Binunicode8Exact, thm := some ``binunicode8Exact_refuted
    bug := some "pickle-loads-oversize-class"
    notes := "A length of 2**63: OverflowError in C, UnpicklingError in Python. BINBYTES8 and BYTEARRAY8 differ the same way (reproducer)." },
  { id := "pickle-load-dict-odd-class", pyFile := "Modules/_pickle.c"
    pyFns := ["load_dict", "_Unpickler.load_dict"]
    statement := "From related states, the DICT handlers raise the same class, or C UnpicklingError for Python IndexError, whenever both raise."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``DictOddExact, thm := some ``dictOddExact_refuted
    bug := some "pickle-c-odd-items-checked-first"
    notes := "MARK [] None None DICT: C rejects the odd count (UnpicklingError), Python first hashes the list key (TypeError)." },
  { id := "pickle-load-setitems-odd-class", pyFile := "Modules/_pickle.c"
    pyFns := ["do_setitems", "load_setitems", "_Unpickler.load_setitems"]
    statement := "From related states, the SETITEMS handlers raise the same class, or C UnpicklingError for Python IndexError, whenever both raise."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``SetitemsOddExact, thm := some ``setitemsOddExact_refuted
    bug := some "pickle-c-odd-items-checked-first"
    notes := "{} MARK [] None None SETITEMS: UnpicklingError in C, TypeError in Python." },
  { id := "pickle-loads-trunc-class", pyFile := "Modules/_pickle.c"
    pyFns := ["load_binint", "_Unpickler.load_binint"]
    statement := "On every data-only stream on which pickle.loads raises UnpicklingError, pickle._loads raises UnpicklingError too."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``LoadsTruncClass, thm := some ``loadsTruncClass_refuted
    bug := some "pickle-py-unpickler-raw-exceptions"
    notes := "J\\x01\\x02: C 'pickle data was truncated', Python struct.error. This is the ReadErr exemption of the per-opcode entries: where C's reader runs out, Python's class is not pinned." },
  { id := "pickle-reader-twins", pyFile := "Lib/pickle.py"
    pyFns := ["_Unframer.read", "_Unframer.readline"]
    statement := "From every pair of related states over a bytes input, framed or not, read(n) and readline() of the Python unframer and the C reader return the same bytes into related states, or both raise UnpicklingError, or C raises a read error (input ran out) where Python returns what is left and is at the end of its input."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``ReaderTwins, thm := some ``readerTwins_proven
    notes := "DecStep.lean, DecLine.lean. The relation covers C still inside a frame and C having left a used-up frame. Payloads of 1 MiB or more read in chunks are pickle-frame-chunk-twins." },
  { id := "pickle-frame-twins", pyFile := "Lib/pickle.py"
    pyFns := ["_Unframer.load_frame", "load_frame"]
    statement := "For a stream starting with a FRAME of any length, the two unpicklers accept the same streams and return equal objects."
    source := "PEP 3154; invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``FrameTwins, thm := some ``frameTwins_refuted
    bug := some "pickle-c-nul-in-text-args"
    notes := "A frame around I12\\0: the body is unconstrained, so a divergence outside a frame is one inside it. A frame longer than the data no longer differs: pickle-frame-read." },
  { id := "pickle-frame-read", pyFile := "Lib/pickle.py"
    pyFns := ["_Unframer.load_frame", "_Unframer._chunked_file_read", "_Unpickler.load_frame", "load_frame"]
    statement := "FRAME n at the start of a stream, for every n up to sys.maxsize: with fewer than n bytes left both unpicklers raise, EOFError in Python; otherwise both hold exactly the next n bytes as the frame and continue at its first byte."
    source := "PEP 3154: a frame of the stated length; python/cpython#128853", status := .proven
    prop := ``FrameRead, thm := some ``frameRead_proven
    notes := "chunkedFileRead_run shows the chunk loop reads what one file_read would, on a BytesIO." },
  { id := "pickle-frame-chunk-twins", pyFile := "Modules/_pickle.c"
    pyFns := []
    statement := "A BINBYTES payload that runs past the end of its frame is rejected by both unpicklers, wherever the frame ends."
    source := "invariant: C accelerator vs pure-Python twin; the check in _Unpickler_ReadInto, Modules/_pickle.c:1514-1562; Lib/pickle.py:284-295", status := .refuted
    prop := ``FrameChunkTwins, thm := some ``frameChunkTwins_refuted
    bug := some "pickle-c-frame-chunk-straddle"
    notes := "A frame ending 1 MiB into a 2 MiB payload: the chunked read of 3.15 leaves the frame without an error; Python raises. C rejects every other frame end. BYTEARRAY8 is accepted by both twins at such a frame end, so it is not a twin difference." },
  { id := "pickle-put-twins", pyFile := "Modules/_pickle.c"
    pyFns := ["load_put"]
    statement := "For every decimal PUT index, the two unpicklers accept the same stream and return equal objects."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``PutTwins, thm := some ``putTwins_refuted
    bug := some "pickle-c-put-index-ssize"
    notes := "Index 2**63: OverflowError in C. Maintainers: not a bug (python/cpython#144410)." },
  { id := "pickletools-read-uint-exact", pyFile := "Lib/pickletools.py"
    pyFns := ["read_uint1", "read_uint2", "read_uint4", "read_uint8"]
    statement := "At any position of any stream, read_uint1, 2, 4 and 8 return the integer struct.pack wrote and advance by its size, and raise ValueError on fewer bytes."
    source := "docstrings of the readers, Lib/pickletools.py:214-308", status := .proven
    prop := ``ReadUintExact, thm := some ``readUintExact_proven },
  { id := "pickletools-read-int4-exact", pyFile := "Lib/pickletools.py"
    pyFns := ["read_int4"]
    statement := "At any position of any stream, read_int4 returns every int struct.pack('<i') wrote, negative ones included, and raises ValueError('not enough data in stream to read int4') on fewer than four bytes."
    source := "docstring of read_int4, Lib/pickletools.py:254-266", status := .proven
    prop := ``ReadInt4Exact, thm := some ``readInt4Exact_proven },
  { id := "pickletools-read-bytes-exact", pyFile := "Lib/pickletools.py"
    pyFns := ["read_bytes1", "read_string1", "read_bytes4", "read_bytes8", "read_bytearray8", "read_uint1", "read_uint4", "read_uint8"]
    statement := "At any position of any stream, read_bytes1, read_string1, read_bytes4, read_bytes8 and read_bytearray8 return a complete payload (latin-1 text for string1) and stop after it; raise 'expected n bytes in a <name>, but only m remain' on a short payload, the count reader's ValueError on a short count, and '<name> byte count > sys.maxsize: n' on an 8-byte count above sys.maxsize."
    source := "docstrings of the readers, Lib/pickletools.py:411-593", status := .proven
    prop := ``ReadBytesExact, thm := some ``readBytesExact_proven },
  { id := "pickletools-read-string4-exact", pyFile := "Lib/pickletools.py"
    pyFns := ["read_string4", "read_int4"]
    statement := "At any position of any stream, read_string4 returns the latin-1 text of a complete payload, and raises 'string4 byte count < 0: n' on every negative count, 'expected n bytes in a string4, but only m remain' on a short payload, and read_int4's ValueError on a short count."
    source := "docstring of read_string4, Lib/pickletools.py:440-460", status := .proven
    prop := ``ReadString4Exact, thm := some ``readString4Exact_proven },
  { id := "pickletools-read-long-exact", pyFile := "Lib/pickletools.py"
    pyFns := ["read_long1", "read_long4", "read_uint1", "read_int4"]
    statement := "At any position of any stream, read_long1 and read_long4 return decode_long of a complete payload (so encode_long reads back), and raise 'not enough data in stream to read long1/long4' on a short payload, the count reader's ValueError on a short count, and for read_long4 'long4 byte count < 0: n' on every negative count."
    source := "LONG1 and LONG4 format, Lib/pickletools.py:875-937", status := .proven
    prop := ``ReadLongExact, thm := some ``readLongExact_proven },
  { id := "pickletools-read-unicode-exact", pyFile := "Lib/pickletools.py"
    pyFns := ["read_unicodestring1", "read_unicodestring4", "read_unicodestring8", "read_uint1", "read_uint4", "read_uint8"]
    statement := "At any position of any stream, read_unicodestring1, 4 and 8 return the utf-8/surrogatepass decoding of a complete payload or its UnicodeDecodeError, and raise 'expected n bytes in a <name>, but only m remain' on a short payload, the count reader's ValueError on a short count, and '<name> byte count > sys.maxsize: n' on an 8-byte count above sys.maxsize."
    source := "docstrings of the readers, Lib/pickletools.py:631-737", status := .proven
    prop := ``ReadUnicodeExact, thm := some ``readUnicodeExact_proven },
  { id := "pickletools-read-float8-exact", pyFile := "Lib/pickletools.py"
    pyFns := ["read_float8"]
    statement := "read_float8 consumes exactly the eight bytes of a BINFLOAT, and raises ValueError on fewer."
    source := "docstring of read_float8, Lib/pickletools.py:837-850", status := .proven
    prop := ``ReadFloat8Exact, thm := some ``readFloat8Exact_proven
    notes := "The value of the bytes as a float is struct.unpack's: compared bit for bit by the difftest." },
  { id := "pickletools-read-unicodenl", pyFile := "Lib/pickletools.py"
    pyFns := ["read_unicodestringnl"]
    statement := "read_unicodestringnl is raw-unicode-escape on the line, as in load_unicode, and raises ValueError when the newline is missing."
    source := "twin: pickletools vs pickle", status := .proven
    prop := ``ReadUnicodeNl, thm := some ``readUnicodeNl_proven },
  { id := "pickletools-decimal-short-twin", pyFile := "Lib/pickletools.py"
    pyFns := ["read_decimalnl_short"]
    statement := "On every complete line, read_decimalnl_short and the unpickler's load_int accept the same lines and return the same int or bool, although only one of them keeps the newline for int()."
    source := "twin: pickletools vs pickle", status := .proven
    prop := ``DecimalShortTwin, thm := some ``decimalShortTwin_proven },
  { id := "pickletools-decimal-long-twin", pyFile := "Lib/pickletools.py"
    pyFns := ["read_decimalnl_long"]
    statement := "On every complete line, read_decimalnl_long and the unpickler's load_long return the same int or raise the same exception, message included."
    source := "twin: pickletools vs pickle", status := .proven
    prop := ``DecimalLongTwin, thm := some ``decimalLongTwin_proven },
  { id := "pickletools-read-stringnl-plain", pyFile := "Lib/pickletools.py"
    pyFns := ["read_stringnl"]
    statement := "read_stringnl on a line quoted with either quote and without backslashes returns the text between the quotes, at any position of any stream."
    source := "docstring of read_stringnl, Lib/pickletools.py:317-342", status := .proven
    prop := ``ReadStringnlPlain, thm := some ``readStringnlPlain_proven
    notes := "Lines with escapes go through the same escape decoder as load_string and are difftested. A lone quote is accepted here and rejected by load_string; maintainers hold pickletools may be more lenient (python/cpython#127045)." },
  { id := "pickletools-read-stringnl-exact", pyFile := "Lib/pickletools.py"
    pyFns := ["read_stringnl"]
    statement := "At any position of any stream, read_stringnl with its defaults returns b decoded as latin-1 from the line repr(b)[1:] with either quote (embedded escapes undone); and for every decode, stripquotes and encoding its callers pass, on every line: 'no newline found when trying to read stringnl' without a newline; with stripquotes=False the whole line goes to the decode step; the one-byte line ' or \" gives '' (b'' without decode); q + body + q gives the decode step of body; a line that starts with a quote and does not end with it raises 'string quote %r not found at both ends of %r'; any other line, the empty one included, raises 'no string quotes around %r'. The decode step is the bytes untouched without decode, else escape_decode then a strict decode with the encoding. The callers' calls (defaults, stringnl_noescape, decode=False stripquotes=False) are these instances."
    source := "docstring of read_stringnl, Lib/pickletools.py:317-362", status := .proven
    prop := ``ReadStringnlExact, thm := some ``readStringnlExact_proven
    notes := "The two messages that embed reprs are compared by prefix (the ~ messages); the difftest compares them in full. Wrong functions rejected on 3.15.2 (mutated pickletools.py): a reader that rejects a lone quote, one that escape-decodes without decode, one that strips quotes with stripquotes=False, one that ignores encoding." },
  { id := "pickletools-noescape-verbatim", pyFile := "Lib/pickletools.py"
    pyFns := ["read_stringnl_noescape"]
    statement := "read_stringnl_noescape returns every decodable line as load_global and load_persid read it, untouched."
    source := "stringnl_noescape descriptor, Lib/pickletools.py:377-386; twin", status := .refuted
    prop := ``NoescapeVerbatim, thm := some ``noescapeVerbatim_refuted
    bug := some "pickle-tools-noescape-decodes-escapes"
    notes := "A line ending in a backslash raises ValueError, and valid protocol 0 persistent ids reach it." },
  { id := "pickletools-noescape-no-backslash", pyFile := "Lib/pickletools.py"
    pyFns := ["read_stringnl_noescape", "read_stringnl_noescape_pair", "read_stringnl"]
    statement := "On every line without a backslash, read_stringnl_noescape returns the UTF-8 decoding of the line or raises UnicodeDecodeError, and read_stringnl_noescape_pair joins two such lines with a space."
    source := "stringnl_noescape descriptor; twin", status := .proven
    prop := ``NoescapeNoBackslash, thm := some ``noescapeNoBackslash_proven
    notes := "The hypothesis is exactly the refuted case." },
  { id := "pickletools-read-floatnl-exact", pyFile := "Lib/pickletools.py"
    pyFns := ["read_floatnl", "read_stringnl"]
    statement := "At any position of any stream, read_floatnl returns float() of the bytes of the line without its newline (PyFloat_FromString on bytes, the float() load_float calls), as its eight big-endian bytes, and stops after the newline; it raises float()'s 'could not convert string to float: %r' of the bytes, and 'no newline found when trying to read stringnl' without a newline. Witnesses: b'-1.25\\n6' gives -1.25 and stops before 6; b'\\xa01\\n' and b'\\\\x31\\n' raise; b'1_0\\n' gives 10.0."
    source := "docstring of read_floatnl, Lib/pickletools.py:815-822", status := .proven
    prop := ``ReadFloatnlExact, thm := some ``readFloatnlExact_proven
    notes := "Wrong functions rejected on 3.15.2: float of the latin-1 str (b'\\xa01' gives 1.0), float of the escape-decoded bytes, a reader without the newline check, float(int(s))." },
  { id := "pickletools-genops-fuel", pyFile := "Lib/pickletools.py"
    pyFns := ["_genops", "genops"]
    statement := "_genops ends on every byte string, with or without tell: len(data) + 1 rounds suffice and more change nothing."
    source := "invariant: no hang", status := .proven
    prop := ``GenopsFuelEnough, thm := some ``genopsFuelEnough_proven
    notes := "Rests on every reader moving forward and staying inside the data, read_floatnl included." },
  { id := "pickletools-genops-wellformed", pyFile := "Lib/pickletools.py"
    pyFns := ["_genops", "genops"]
    statement := "On every byte string the model of genops accepts, the opcodes start at 0, are contiguous, move forward, stay inside the data, and STOP is the last and only STOP."
    source := "invariant; docstring of genops, Lib/pickletools.py:2328-2351", status := .proven
    prop := ``GenopsWellFormed, thm := some ``genopsWellFormed_proven
    notes := "FLOAT opcodes are parsed by read_floatnl (float() of the line's bytes)." },
  { id := "pickletools-genops-exact", pyFile := "Lib/pickletools.py"
    pyFns := ["_genops", "genops"]
    statement := "One round of _genops at any position of any stream raises 'pickle exhausted before seeing STOP' with no byte left and 'at position %s, opcode %r unknown' on an unknown byte (<unknown> without tell), and otherwise returns the opcode, its reader's argument and tell() before and after it (None without tell). genops returns argument-free opcodes followed by STOP at their positions and stops at the STOP; without tell it returns the same opcodes with no positions, and raises exactly when the stream does."
    source := "docstring of genops, Lib/pickletools.py:2296-2351", status := .proven
    prop := ``GenopsExact, thm := some ``genopsExact_proven },
  { id := "pickletools-dis-no-indexerror", pyFile := "Lib/pickletools.py"
    pyFns := ["dis"]
    statement := "dis reports bad streams with ValueError: it never raises IndexError."
    source := "docstring of dis, Lib/pickletools.py:2448-2459", status := .refuted
    prop := ``DisNoIndexError, thm := some ``disNoIndexError_refuted
    bug := some "pickle-tools-dis-mark-indexerror"
    notes := "b'(\\x85t.': TUPLE1 consumes the mark, then TUPLE walks off the emulated stack. Only malformed streams, which both unpicklers reject. Separately, repr(arg) stops dis on ints past the 4300-digit limit, on valid pickles: a deliberate limit, not recorded as a bug." },
  { id := "pickletools-dis-follows-genops", pyFile := "Lib/pickletools.py"
    pyFns := ["dis", "_genops", "genops"]
    statement := "When dis raises nothing, genops accepts the stream and the last line printed is the maximum protocol over its opcodes."
    source := "docstring of dis, Lib/pickletools.py:2424-2460", status := .proven
    prop := ``DisFollowsGenops, thm := some ``disFollowsGenops_proven
    notes := "The text of each line, the indentation and the annotations are difftested exactly." },
  { id := "pickletools-dis-checks", pyFile := "Lib/pickletools.py"
    pyFns := ["dis", "_genops", "genops"]
    statement := "At any position of any stream and from any emulated state, dis raises genops' exception, 'no MARK exists on stack', 'stack is empty -- can't store into memo', 'can't store markobject in the memo', 'memo key %r has never been stored into', 'tries to pop %d items from stack with only %d items' and 'stack not empty after STOP: %r' exactly when the source's checks fire, and a STOP on a one-item stack prints its line and the highest protocol and raises nothing."
    source := "docstring of dis, Lib/pickletools.py:2448-2459; :2491-2592", status := .proven
    prop := ``DisChecks, thm := some ``disChecks_proven
    notes := "The arguments are assumed to have a repr: characters outside Latin-1 are outside the model, and ints past the 4300-digit limit raise from repr first; floats print by float_repr. This dis is the one of ToolsDisIO.lean with the colourless theme and an io.StringIO (disIO_bridge, a conjunct of pickletools-dis-exact)." },
  { id := "pickletools-dis-exact", pyFile := "Lib/pickletools.py"
    pyFns := ["dis", "_genops", "genops"]
    statement := "For any out.write callback (which may raise), theme, indentlevel, annotate and memo dict, from any emulated state, one round of dis on an opcode genops returned writes the position and then the line (code, indentation, coloured name, argument as ascii or repr, mark message, annotation at the column hint, visible length without colour) and: a plain opcode pops stack_before and pushes stack_after, a MARK pushing its position; an opcode taking a MARK drops the stack down to the mark, pops the mark stack, prints (MARK at p), then pops stack_before.index(markobject) items or raises 'tries to pop'; POP on a mark pops it; PUT/BINPUT/LONG_BINPUT store the top as memo[arg] between the two writes; MEMOIZE stores memo[len(memo)] and prints (as n); GET pushes the stored object; a raising write ends the round with its exception. After STOP it writes the highest protocol in four writes and raises 'stack not empty after STOP' on leftovers. On a stream genops accepts the run is these rounds over genops' list; a raising theme or tell ends dis before any write. A failing check does not raise at once: the round writes the position and the whole offending line (with its argument, and (as n) for MEMOIZE), a raising write winning, and only then raises with the memo unchanged: 'no MARK exists on stack' for an opcode taking a MARK (or POP on a markobject) with an empty mark stack, 'stack is empty -- can't store into memo' and 'can't store markobject in the memo' for the PUT family and MEMOIZE, 'memo key %r has never been stored into' for the GET family, 'tries to pop n items from stack with only m items' for a short stack. With the colourless theme and a StringIO it is the dis of pickletools-dis-checks. Witnesses (3.15.2): b'(lp0\\ng0\\na.' plain and coloured with annotate=30, b'N.', b'NNp0\\n.' leaving memo {0: None} after its ValueError, a writer raising on its third call; the text before each check's ValueError for b'g0\\n.', b'0.', b'p0\\n.', b'(p0\\n.', b't.', b'(\\x94.'."
    source := "docstring of dis, Lib/pickletools.py:2423-2460; :2466-2592 (delayed complaint :2567-2572)", status := .proven
    prop := ``DisWhole, thm := some ``disWhole_proven
    notes := "Scope: get_theme's result is an input (an action that may raise); the visible length is that of the colourless line, which is len(decolor(line)) for ANSI-code themes; memo keys are ints and values stack objects, untouched by out.write; the pickle is bytes or a file whose read/readline do not raise, with tell working, absent, or always raising. Wrong functions rejected on 3.15.2: no memo store, no stack_after push, indentation by the stack, no (as n), annotation column without max, a dis that swallows a raising write; a dis that raises a failing check before printing the line fails DisErrExact and DisErrWitness." },
  { id := "pickletools-main-exact", pyFile := "Lib/pickletools.py"
    pyFns := ["_main", "dis", "_genops", "genops"]
    statement := "From the parsed Namespace, for any world of files and streams whose callbacks may raise: without -o the loop writes to sys.stdout; with -o it opens the file first (its exception ends _main with nothing written), runs the loop and closes it in finally, close's exception replacing the loop's. For each argument in order: with several files the preamble format(name=...) plus a newline in one write (<stdin> for -), a format exception propagating; then dis of sys.stdin.buffer for -, from where the previous - stopped reading (just after its STOP; tell reports the absolute offset), or of the file opened with with from offset 0 with that file's own tell, which may raise (a FIFO, /dev/stdin on a pipe) (open's exception propagating, close run even when dis raised), with indentlevel, annotate 30 or 0, and the memo carried over with -m or a new one; the first exception ends the loop. Witnesses (3.15.2): two files sharing memo key 0 work with -m and fail without, -a -l 0, a missing file, -o, stdin on a pipe, a FIFO path, and - - / - - - / -m - a.pkl - with stdin redirected from a file holding two pickles."
    source := "Lib/pickletools.py:2888-2930 (after parse_args :2911-2930); Doc/library/pickletools.rst:27-80", status := .proven
    prop := ``MainWhole, thm := some ``mainWhole_proven
    notes := "Scope: argparse is not modelled (the Namespace is the input; usage errors and --help are out); str.format of the preamble is an explicit function; reads do not raise; stdin starts at offset 0. Wrong functions rejected on 3.15.2: a preamble for a single file, a memo never kept, annotate 1, the name - instead of <stdin>, -o ignored." },
  { id := "pickletools-main-cli", pyFile := "Lib/pickletools.py", pyFns := ["_main"]
    statement := "pickletools._main(args), whole body from the command line on (sys.argv[1:] for None), for every world: argparse with one or more pickle_file, -o/--output FILE, -m/--memo, -l/--indentlevel int (4), -a/--annotate, -p/--preamble TEXT ('==> {name} <=='), -h (help and SystemExit(0); an error: its message and SystemExit(2)). With -m one new dict is the memo of every call, else None; annotate is 30 with -a, else 0. The output is open(FILE, 'w') for -o, else sys.stdout. For each file in order: if there are several, preamble.format(name=file, or '<stdin>' for '-') and a newline are written to the output; then dis(file, output, memo, indentlevel, annotate) runs on sys.stdin.buffer for '-', else on open(file, 'rb'), which is closed however dis ends. At the end, also after an exception, the output is closed unless it is what sys.stdout is then. An exception ends the run at once and is passed on; one of a close replaces it. No other function meets this."
    source := "Lib/pickletools.py:2888-2930; Lib/argparse.py:2148-2504, :2942-2958; Doc/library/pickletools.rst, command-line usage", status := .proven
    prop := ``PyLean.CoreLibs.Cli.Files.PtLaw, thm := some ``PyLean.CoreLibs.Cli.Files.ptLaw_proven
    notes := "What dis writes is in its own entries. argparse is the mirror in CoreLibs/Cli/Argparse.lean, with nargs='+' as '*' plus the error for an empty list (Files.lean). Limits: gettext gives the English messages, the texts of usage and help are operations of the world (so the description of the parser and the '+' in its usage line are not in the model), the arguments are exact str, and __exit__ of a file gives a false value. Wrong functions refuted: ptNoAnnotate_wrong (no -a), ptOutFlag_wrong (-o without a value), ptIndent_wrong (default 0), ptNoClose_wrong (output left open after an exception), ptAlways_wrong (the line for one file too). Test: difftest/mend3_files_diff.py." },
  { id := "pickletools-main-stdin-pipe", pyFile := "Lib/pickletools.py"
    pyFns := ["_main", "_genops"]
    statement := "python -m pickletools - disassembles a pickle on standard input, whatever kind of file stdin is."
    source := "Doc/library/pickletools.rst:78-80 (- to indicate reading from standard input)", status := .refuted
    prop := ``MainStdinPipe, thm := some ``mainStdinPipe_refuted
    bug := some "pickle-tools-main-stdin-pipe"
    notes := "On a pipe or a terminal sys.stdin.buffer.tell() raises OSError (Illegal seek), and _genops calls it before reading (:2300-2306): `printf 'N.' | python -m pickletools -` fails. Works only when stdin is a regular file." },
  { id := "pickletools-optimize-raw-copy", pyFile := "Lib/pickletools.py"
    pyFns := ["optimize", "_genops"]
    statement := "optimize returns a stream without memo or frame opcodes, of protocol below 4, unchanged up to its STOP, at any opcode size."
    source := "docstring of optimize, Lib/pickletools.py:2356-2357", status := .proven
    prop := ``OptimizeRawCopy, thm := some ``optimizeRawCopy_proven
    notes := "Covers only the copying path, by hypothesis. Removing PUTs, renumbering and reframing are stated in pickletools-optimize-exact." },
  { id := "pickletools-optimize-exact", pyFile := "Lib/pickletools.py"
    pyFns := ["optimize", "_genops"]
    statement := "On every stream genops accepts whose memo opcodes store distinct keys and whose GETs read keys stored earlier (as every pickle.dumps output does), optimize returns the PROTO header, then every opcode except FRAME and the PUTs no GET uses, each kept PUT and each GET renumbered to the rank of its key among the kept PUTs and written by pickle._Pickler at the stream's protocol, framed again from protocol 4."
    source := "docstring of optimize, Lib/pickletools.py:2356-2357; invariant", status := .proven
    prop := ``OptimizeExact, thm := some ``optimizeExact_proven
    notes := "Probed on 3.15.2: a Python transcription of the statement agrees with pickletools.optimize on about 6000 real pickles at every protocol, with unused PUTs inserted. A key stored twice, or a GET before its PUT, is outside the hypothesis and difftested; see pickletools-optimize-get-none." },
  { id := "pickletools-optimize-get-none", pyFile := "Lib/pickletools.py"
    pyFns := []
    statement := "On a GET of a key no PUT stored, optimize leaks TypeError from pickler.get(None) at protocol 1 and up, and writes b'gNone\\n' at protocol 0."
    source := "Lib/pickletools.py:2374-2378, :2407-2408; Lib/pickle.py:553-560", status := .proven
    prop := ``OptimizeGetNone, thm := some ``optimizeGetNone_proven
    notes := "Two worked examples of the case OptimizeExact leaves out, so no coverage is claimed. Not recorded as a bug: a malformed stream." },
  { id := "pickle-optimize-sound", pyFile := "Lib/pickletools.py"
    pyFns := ["optimize"]
    statement := "On a stream an unpickler accepts, that unpickler returns an equal object from optimize(stream)."
    source := "docstring of optimize; invariant", status := .open
    prop := ``OptimizeSound
    notes := "Open: pickletools-optimize-exact gives the output exactly; what is missing is a simulation of each unpickler on the input and on that output, relating memo indices through the ranks. Fuzz evidence: 29941 real pickles, recursive ones included, no difference in either unpickler; idempotent; never grew." },
  { id := "pickle-unframer-chunked", pyFile := "Lib/pickle.py"
    pyFns := ["_Unframer._chunked_file_read"]
    statement := "For every user file, size and state, _chunked_file_read(size) makes calls file_read(req size k): min(size, 1 MiB), then each as large as the total so far, the last only what is missing (totals min(size, 2**20 * 2**k), summing to size); it stops after the call that reaches size or after the first answer that leaves the length different from the total asked (short or long); it returns the concatenation; a raise propagates with the calls made so far."
    source := "Lib/pickle.py:310-317 (comment :191-194 on reading in chunks); invariant", status := .proven
    prop := ``U.ChunkedSpec, thm := some ``U.chunkedSpec_proven
    notes := "Unfolds growLoop (the while of :313-316) against growSteps, whose k-th call is req size k in closed form. Wrong functions that fail: one file_read(size) (a 5 MiB+3 read makes 4 calls 1, 1, 2, 1 MiB+3 on 3.15.2); fixed 1 MiB chunks; continuing after a short answer; stopping only on len(b) < cursize (an over-long answer stops the loop: 3.15.2 returns 1 MiB+1 bytes from one call). " ++ unpDiffNote },
  { id := "pickle-unframer-read", pyFile := "Lib/pickle.py"
    pyFns := ["_Unframer.read", "_Unframer.__init__"]
    statement := "For every user file, n and state: inside a frame, the next n bytes of it with the frame advanced; an exhausted frame (and n != 0) is dropped and file_read(n) answers in one unchunked call; fewer than n bytes left in the frame raise UnpicklingError('pickle exhausted before end of frame') with the frame consumed; without a frame (as __init__ leaves it, current_frame = None) the chunked read."
    source := "Lib/pickle.py:262-265, :284-295", status := .proven
    prop := ``U.ReadSpec, thm := some ``U.readSpec_proven
    notes := "Wrong functions that fail: chunking the read after an exhausted frame (one call of n); returning the short rest of a frame instead of raising; not dropping the exhausted frame (the frame field); reading from the frame first after __init__. " ++ unpDiffNote },
  { id := "pickle-unframer-readline", pyFile := "Lib/pickle.py"
    pyFns := ["_Unframer.readline"]
    statement := "For every user file and state: inside a frame, the rest of the frame up to and including its first newline (lineOf, pinned as a prefix with no earlier newline); an exhausted frame is dropped and file_readline() answers, unchecked; a frame rest with no newline is consumed and raises UnpicklingError('pickle exhausted before end of frame'); without a frame, file_readline() unchecked."
    source := "Lib/pickle.py:297-308", status := .proven
    prop := ``U.ReadlineSpec, thm := some ``U.readlineSpec_proven
    notes := "Wrong functions that fail: checking the newline of the file's answer too (the no-frame branch returns b'ab' as is); returning the frame rest without a newline; reading past the first newline; keeping the exhausted frame. " ++ unpDiffNote },
  { id := "pickle-unframer-readinto", pyFile := "Lib/pickle.py"
    pyFns := ["_Unframer.readinto"]
    statement := "For every user file, buffer and state: inside a frame, the next len(buf) bytes overwrite buf and len(buf) is returned; an exhausted frame (len(buf) != 0) is dropped, buf[:] = file_read(n) and n is returned whatever the file answered; fewer bytes left copy over the start of buf and raise UnpicklingError; without a frame buf[:] = file_read(n), returning n."
    source := "Lib/pickle.py:267-282", status := .proven
    prop := ``U.ReadintoSpec, thm := some ``U.readintoSpec_proven
    notes := "Smoke-tested on 3.15.2: no frame, buf of 5, file answering b'abc' returns 5 with buf b'abc'; frame b'xy' and buf of 5 raises with buf b'xy' followed by three NUL bytes. Wrong functions that fail: returning the length of the file's answer; leaving buf untouched before the frame raise; padding buf to n. " ++ unpDiffNote },
  { id := "pickle-unframer-load-frame", pyFile := "Lib/pickle.py"
    pyFns := ["_Unframer.load_frame"]
    statement := "For every user file, size and state: a current frame is read to its end, and if anything was left UnpicklingError('beginning of a new frame before end of current frame'); then the chunked read of size bytes, EOFError if fewer came back (the old frame stays, consumed), else the bytes (all of them, more than size included) become the new frame at position 0."
    source := "Lib/pickle.py:319-326", status := .proven
    prop := ``U.StartFrameSpec, thm := some ``U.startFrameSpec_proven
    notes := "Wrong functions that fail: raising without consuming the old frame (3.15.2: tell() is 2 of 2 after the raise); keeping the old frame position; installing a short frame; truncating an over-long answer to size. " ++ unpDiffNote },
  { id := "pickle-load-frame-user-file", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_frame"]
    statement := "For every user file and state: unpack('<Q', self.read(8)) (read's exception propagates; another length raises struct.error 'unpack requires a buffer of 8 bytes'), ValueError('frame size > sys.maxsize: N') for N >= 2**63, else _Unframer.load_frame(N)."
    source := "Lib/pickle.py:1369-1373", status := .proven
    prop := ``U.LoadFrameSpec, thm := some ``U.loadFrameSpec_proven
    notes := "The maxsize branch is reachable (8 bytes with the top bit set); the earlier FrameRead entry assumed it away. Wrong functions that fail: no maxsize check; a signed unpack; checking the size against the data left. " ++ unpDiffNote },
  { id := "pickle-load-binbytes-user-file", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_binbytes"]
    statement := "For every user file and state: unpack('<I', self.read(4)) (struct.error on another length; exceptions propagate), then self.read(N) pushed as bytes as it came back, short or long; the > maxsize test cannot fire; nothing but the file log, frame and the pushed value changes."
    source := "Lib/pickle.py:1483-1488", status := .proven
    prop := ``U.LoadBinbytesSpec, thm := some ``U.loadBinbytesSpec_proven
    notes := "Smoke-tested on 3.15.2: a file answering b'abc!!' to read(3) gives b'abc!!'. Wrong functions that fail: a signed '<i' length; raising on a short payload (Python pushes it); pushing onto the metastack's list. " ++ unpDiffNote },
  { id := "pickle-load-short-binbytes-user-file", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_short_binbytes"]
    statement := "For every user file and state: self.read(1)[0] (IndexError 'index out of range' on an empty answer; an answer longer than 1 byte uses its first byte), then self.read(N) pushed as bytes as it came back."
    source := "Lib/pickle.py:1558-1560", status := .proven
    prop := ``U.LoadShortBinbytesSpec, thm := some ``U.loadShortBinbytesSpec_proven
    notes := "Wrong functions that fail: struct.error on a long count answer; the last byte as count; skipping the payload read when N is 0 (read(0) is still a logged call). " ++ unpDiffNote },
  { id := "pickle-load-binbytes8-user-file", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_binbytes8"]
    statement := "For every user file and state: unpack('<Q', self.read(8)); a size >= 2**63 raises UnpicklingError(\"BINBYTES8 exceeds system's maximum size of 9223372036854775807 bytes\"); else self.read(N) pushed as it came back."
    source := "Lib/pickle.py:1511-1516", status := .proven
    prop := ``U.LoadBinbytes8Spec, thm := some ``U.loadBinbytes8Spec_proven
    notes := "Wrong functions that fail: no maxsize check (a read of 2**63 bytes); a check against 2**64; reading before the check. " ++ unpDiffNote },
  { id := "pickle-load-binfloat", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_binfloat"]
    statement := "For every user file and state: unpack('>d', self.read(8))[0] pushes the float whose binary64 bits are the 8 bytes read big-endian (NaN payloads kept), struct.error on another length."
    source := "Lib/pickle.py:1451-1452", status := .proven
    prop := ``U.LoadBinfloatSpec, thm := some ``U.loadBinfloatSpec_proven
    notes := "The difftest compares struct.pack('>d') bits, NaNs with payloads included. Wrong functions that fail: little-endian bits; accepting a long answer; pushing an int. " ++ unpDiffNote },
  { id := "pickle-load-get-user-file", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_get"]
    statement := "For every user file and state: int(self.readline()[:-1]) (the last byte dropped whatever it is; int's ValueError propagates), then self.memo[i] pushed, or UnpicklingError('Memo value not found at index i') for a key not in the memo, negative and huge keys included."
    source := "Lib/pickle.py:1750-1756", status := .proven
    prop := ``U.LoadGetSpec, thm := some ``U.loadGetSpec_proven
    notes := "Wrong functions that fail: stripping only a newline; KeyError leaking; looking up len(memo)-based indices. " ++ unpDiffNote },
  { id := "pickle-load-put-user-file", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_put"]
    statement := "For every user file and state: int(self.readline()[:-1]), ValueError('negative PUT argument') below 0, IndexError on an empty stack, else memo[i] = stack[-1] as a dict store (memoSet_lookup: the key gets the value, others keep theirs), any key however sparse."
    source := "Lib/pickle.py:1777-1781", status := .proven
    prop := ``U.LoadPutSpec, thm := some ``U.loadPutSpec_proven
    notes := "Wrong functions that fail: appending a second entry for an existing key; accepting -1; storing before checking the stack. " ++ unpDiffNote },
  { id := "pickle-load-binput-user-file", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_binput"]
    statement := "For every user file and state: self.read(1)[0] (the i < 0 test cannot fire), IndexError on an empty stack, else memo[i] = stack[-1], for every byte i whatever the memo holds."
    source := "Lib/pickle.py:1784-1788", status := .proven
    prop := ``U.LoadBinputSpec, thm := some ``U.loadBinputSpec_proven
    notes := "No hypothesis on the key (the twin entry assumed i < 32 or i <= 2*len(memo)). Wrong functions that fail: ignoring keys >= 32; memo[len(memo)]; reading the stack before the index. " ++ unpDiffNote },
  { id := "pickle-load-long-binput-user-file", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_long_binput"]
    statement := "For every user file and state: unpack('<I', self.read(4)) (the > maxsize test cannot fire), IndexError on an empty stack, else memo[i] = stack[-1] for every i below 2**32."
    source := "Lib/pickle.py:1791-1795", status := .proven
    prop := ``U.LoadLongBinputSpec, thm := some ``U.loadLongBinputSpec_proven
    notes := "Wrong functions that fail: signed index; ignoring sparse keys; storing on a short read. " ++ unpDiffNote },
  { id := "pickle-load-persid", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_persid", "_Unpickler.persistent_load"]
    statement := "For every user file, persistent_load override (any action on the unpickler, raising or re-entering) or the default, and state: readline()[:-1].decode('ascii') where a UnicodeDecodeError of readline (any subclass) or a non-ASCII id becomes UnpicklingError('persistent IDs in protocol 0 must be ASCII strings') and other exceptions of readline propagate; the default persistent_load raises UnpicklingError('unsupported persistent id encountered'); an override's answer is appended to the list self.append was bound to before the call (self.append is a separate attribute: a callback that rebinds self.stack or self.append does not move it)."
    source := "Lib/pickle.py:1357-1358, :1376-1382", status := .proven
    prop := ``U.LoadPersidSpec, thm := some ``U.loadPersidSpec_proven
    notes := "Smoke-tested on 3.15.2: a readline raising UnicodeDecodeError gives the ASCII UnpicklingError; the line 0xff then newline the same; the default raises 'unsupported persistent id encountered'. Wrong functions that fail: catching only the decode (the readline's UnicodeDecodeError would propagate); catching every exception; appending to self.stack after a re-entrant load_mark. " ++ unpDiffNote },
  { id := "pickle-load-binpersid", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_binpersid", "_Unpickler.persistent_load"]
    statement := "For every persistent_load override or the default, and state: self.stack.pop() (IndexError on an empty stack), then persistent_load(pid), whose answer is appended to the list self.append was bound to before the call (so after a re-entrant load_mark, self.stack = [] or self.append = other.append it still lands there); the default raises UnpicklingError('unsupported persistent id encountered') with pid popped."
    source := "Lib/pickle.py:1357-1358, :1385-1387", status := .proven
    prop := ``U.LoadBinpersidSpec, thm := some ``U.loadBinpersidSpec_proven
    notes := "Smoke-tested on 3.15.2: a persistent_load that calls self.load_mark() then returns ('P', pid) on N N Q 1 . gives ('P', None): the value went to the old list. Wrong functions that fail: appending to the current self.stack; appending to self.stack's list after a callback that rebinds self.stack only (self.stack = []); peeking instead of popping; swallowing the callback's exception. " ++ unpDiffNote },
  { id := "pickle-load-stop", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_stop", "_Stop.__init__"]
    statement := "For every state, load_stop pops the top of self.stack and stops with it as _Stop.value (IndexError on an empty stack, even with values below a mark)."
    source := "Lib/pickle.py:96-97, :1884-1886", status := .proven
    prop := ``U.LoadStopSpec, thm := some ``U.loadStopSpec_proven
    notes := "Wrong functions that fail: stopping with the bottom value; peeking without the pop (the stack field); popping the metastack. " ++ unpDiffNote },
  { id := "pickle-load-reduce-callable", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_reduce"]
    statement := "For every callable (any action: raising, re-entering) and state: with stack = self.stack bound first, pop args (IndexError), read func = stack[-1] (IndexError), call func(*args); an exception propagates with func left on the stack; the answer replaces stack[-1] of that same list, IndexError('list assignment index out of range') if the callback emptied it, whatever self.stack is after the call."
    source := "Lib/pickle.py:1728-1732", status := .proven
    prop := ``U.LoadReduceSpec, thm := some ``U.loadReduceSpec_proven
    notes := "Smoke-tested on 3.15.2: a func that calls load_mark() then returns ('R', ()) on a stream ending R 1 . gives ('R', ()). Any callable, not the five globals of the twin entry. Wrong functions that fail: writing to self.stack after the call; pushing instead of replacing; popping func before the call. " ++ unpDiffNote },
  { id := "pickle-load-newobj", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_newobj"]
    statement := "For every cls.__new__ (any action) and state: pop args, pop cls (IndexError 'pop from empty list' for each), cls.__new__(cls, *args); its answer is appended with self.append looked up after the call (the list it is bound to then, which a callback may have made differ from self.stack); an exception propagates with both popped."
    source := "Lib/pickle.py:1649-1653", status := .proven
    prop := ``U.LoadNewobjSpec, thm := some ``U.loadNewobjSpec_proven
    notes := "Wrong functions that fail: binding the append target before the call (differs after a re-entrant load_mark); popping cls first; leaving args on the stack on error. " ++ unpDiffNote },
  { id := "pickle-load-newobj-ex", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_newobj_ex"]
    statement := "For every cls.__new__ (any action) and state: pop kwargs, args, cls (IndexError each), cls.__new__(cls, *args, **kwargs); the answer appended through self.append looked up after the call."
    source := "Lib/pickle.py:1656-1661", status := .proven
    prop := ``U.LoadNewobjExSpec, thm := some ``U.loadNewobjExSpec_proven
    notes := "Wrong functions that fail: swapping args and kwargs; dropping kwargs; binding the target before the call. " ++ unpDiffNote },
  { id := "pickle-load-float", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_float"]
    statement := "For every user file and state: self.readline() (its exception propagates), the last byte dropped whatever it is, float() of the rest as bytes (PyFloat_FromString: spaces, underscores, inf/nan, correctly rounded, out-of-range to inf), pushed by its binary64 bits; ValueError('could not convert string to float: ' + repr(bytes)) otherwise."
    source := "Lib/pickle.py:1447-1448; Objects/floatobject.c:149-169, :180-227", status := .proven
    prop := ``U.LoadFloatSpec, thm := some ``U.loadFloatSpec_proven
    notes := "Smoke-tested on 3.15.2: b' -0.0 \\n' pushes -0.0 (sign bit kept), b'1_0.5\\n' 10.5, b'1e400\\n' inf, b'x\\n' raises with repr b'x'. Wrong functions that fail: stripping only a trailing newline (a line with no newline loses its last digit); parsing as str (the message would show 'x' not b'x'); raising OverflowError for 1e400; reading with read(n). " ++ unpDiffNote },
  { id := "pickle-decode-string", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler._decode_string"]
    statement := "For every codec (any action: raising, re-entering), encoding and errors (str, lone surrogates included), bytes and state: encoding == 'bytes' gives the bytes; otherwise bytes.decode converts the encoding, then the errors, each raising UnicodeEncodeError(\"'utf-8' codec can't encode ...: surrogates not allowed\") for the first run of surrogates (the exact range) or else ValueError('embedded null character'), before it looks at the bytes, so b'' raises too; then b'' gives '' without the codec, other bytes the codec's answer or exception. pickle._loads(b'U\\x00.', encoding='x\\x00') raises that ValueError."
    source := "Lib/pickle.py:1455-1462; Objects/clinic/bytesobject.c.h:1134-1162; Objects/unicodeobject.c:3480-3489", status := .proven
    prop := ``U.DecodeStringSpec, thm := some ``U.decodeStringSpec_proven
    notes := "Smoke-tested on 3.15.2 through pickle._loads: encoding 'x\\x00' or errors 'x\\x00' -> ValueError embedded null character for b'U\\x00.' and b'U\\x01a.'; 'a\\ud800b' -> UnicodeEncodeError ... character '\\ud800' in position 1; 'a\\udc00\\ud800b\\udc00' -> characters in position 1-2; encoding 'nope' with b'' -> '' and with b'a' LookupError; encoding 'bytes' with errors 'x\\x00' -> b''. Scope: encoding and errors are str (documented); development mode's unicode_check_encoding_errors is not modelled. Wrong functions that fail: returning '' for b'' before the checks (fails the last conjunct); not checking errors (errors 'x\\x00'); checking errors before encoding (a surrogate encoding with a NUL errors gives UnicodeEncodeError, not ValueError); checking even for encoding 'bytes'; reporting only one surrogate of a run. " ++ unpDiffNote },
  { id := "pickle-load-binstring-codec", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_binstring"]
    statement := "For every user file, codec (any action: raising, re-entering), encoding, errors and state: unpack('<i', self.read(4)) (struct.error on another length), UnpicklingError('BINSTRING pickle has negative byte count') below 0, self.read(len) as it comes back; self.append looked up; then _decode_string (pickle-decode-string), whose exception propagates and whose answer goes to the list self.append was bound to before the codec ran."
    source := "Lib/pickle.py:1474-1480", status := .proven
    prop := ``U.LoadBinstringSpec, thm := some ``U.loadBinstringSpec_proven
    notes := "Smoke-tested on 3.15.2: a registered codec whose decoder runs self.stack = [] still pushes onto the old list; an empty payload never calls the decoder. Wrong functions that fail: an unsigned count (b'\\xff\\xff\\xff\\xff' reads 4 GiB); looking self.append up after the decode; returning str for encoding 'bytes'. " ++ unpDiffNote },
  { id := "pickle-load-short-binstring-codec", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_short_binstring"]
    statement := "For every user file, codec, encoding, errors and state: self.read(1)[0] (IndexError on an empty answer), self.read(len), self.append looked up, then _decode_string (pickle-decode-string), its exception propagating and its answer going to the list self.append was bound to before it ran."
    source := "Lib/pickle.py:1552-1555", status := .proven
    prop := ``U.LoadShortBinstringSpec, thm := some ``U.loadShortBinstringSpec_proven
    notes := "Wrong functions that fail: decoding with the default ASCII whatever encoding says; skipping read(0) for a zero count; pushing to self.stack after a codec that rebinds it. " ++ unpDiffNote },
  { id := "pickle-load-string-codec", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_string"]
    statement := "For every user file, codec, encoding, errors and state: self.readline()[:-1]; unless it has at least two bytes with the same quote (' or \") first and last, UnpicklingError('the STRING opcode argument must be quoted'); the quotes stripped, self.append looked up, codecs.escape_decode (its ValueError propagates), then _decode_string."
    source := "Lib/pickle.py:1464-1471", status := .proven
    prop := ``U.LoadStringSpec, thm := some ``U.loadStringSpec_proven
    notes := "Wrong functions that fail: accepting mismatched quotes ('ab\"); decoding before escape_decode; accepting the one-byte line '. " ++ unpDiffNote },
  { id := "pickle-load-bytearray8", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_bytearray8"]
    statement := "For every user file and state: unpack('<Q', self.read(8)); a size >= 2**63 raises UnpicklingError(\"BYTEARRAY8 exceeds system's maximum size of 9223372036854775807 bytes\"); else a fresh bytearray(min(size, 1 MiB)), self.readinto(b), and only if it returned that count the growing loop of self.read calls (the total doubling, stopping at size or when len(b) falls off the total); the bytearray is pushed with whatever it holds."
    source := "Lib/pickle.py:1519-1531", status := .proven
    prop := ``U.LoadBytearray8Spec, thm := some ``U.loadBytearray8Spec_proven
    notes := "Smoke-tested on 3.15.2: a file answering b'+\\xa8\\n' to read(255) pushes bytearray(b'+\\xa8\\n'), short and unchecked. Wrong functions that fail: one read(size) (the 1 MiB-then-doubling calls differ above 1 MiB); looping even when readinto returned less; raising on a short payload; reusing an existing bytearray (the object is fresh). " ++ unpDiffNote },
  { id := "pickle-load-next-buffer", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_next_buffer"]
    statement := "For every buffers iterator (any __next__ action) or none, and state: with self._buffers None UnpicklingError('pickle stream refers to out-of-band data but no *buffers* argument was given'); else next(self._buffers), a StopIteration (any subclass) becoming UnpicklingError('not enough out-of-band buffers') and any other exception propagating; the buffer is pushed with self.append looked up after the call."
    source := "Lib/pickle.py:1534-1542", status := .proven
    prop := ``U.LoadNextBufferSpec, thm := some ``U.loadNextBufferSpec_proven
    notes := "Wrong functions that fail: catching every exception as 'not enough out-of-band buffers'; letting StopIteration escape; pushing onto the list self.append was bound to before the call. " ++ unpDiffNote },
  { id := "pickle-find-class", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.find_class", "_getattribute"]
    statement := "For every audit hook, __import__, getattr (each any action: raising, re-entering), _compat_pickle tables and state: sys.audit runs first; self.proto and self.fix_imports, both state read after it (a hook may rebind either): proto below 3 with fix_imports true renames through NAME_MAPPING, else IMPORT_MAPPING; __import__(module, level=0); self.proto (read again) >= 4 with '.' in the name: sys.modules[module] (KeyError(repr(module))) and getattr along name.split('.') inside try, an AttributeError (any subclass) becoming AttributeError(\"Can't resolve path 'name' on module 'module'\"), others propagating; otherwise getattr(sys.modules[module], name) unchanged. The split's parts joined by '.' give the name and contain no '.'."
    source := "Lib/pickle.py:331-334, :1709-1726; Objects/unicodeobject.c:12707-12800 (repr)", status := .proven
    prop := ``U.FindClassSpec, thm := some ``U.findClassSpec_proven
    notes := "Smoke-tested on 3.15.2: find_class('smkmod', 'C.x') at proto 4 gives \"Can't resolve path 'C.x' on module 'smkmod'\", 'C.__init__' resolves, a missing attribute keeps getattr's own message, an __import__ that does not register gives KeyError 'ghost', proto 2 maps copy_reg and __builtin__.xrange. Scope: Py_UNICODE_ISPRINTABLE is a parameter (repr of non-ASCII names). Smoke-tested on 3.15.2: an audit hook that sets fix_imports = False makes find_class('__builtin__', 'xrange') at proto 2 raise ModuleNotFoundError, where without it range is returned. Wrong functions that fail: reading self.proto or self.fix_imports once before the audit (a hook that sets proto 4 or clears fix_imports changes the branch); a dotted lookup below protocol 4; catching KeyError as the path error; splitting with empty parts dropped ('a..b'); trying IMPORT_MAPPING before NAME_MAPPING. " ++ globDiffNote },
  { id := "pickle-load-global-user-file", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_global"]
    statement := "For every user file, self.find_class (any action) and state: readline()[:-1].decode('utf-8') for the module, then the name line read and decoded (a bad module line raises before the second read), then self.find_class(module, name), its answer pushed with self.append looked up after the call."
    source := "Lib/pickle.py:1664-1668", status := .proven
    prop := ``U.LoadGlobalUSpec, thm := some ``U.loadGlobalUSpec_proven
    notes := "Mirrors the order the twin entry does not (it read both lines first). Wrong functions that fail: reading both lines before decoding (log differs on a bad module line); ASCII decoding; pushing onto the list self.append was bound to before find_class. " ++ globDiffNote },
  { id := "pickle-load-stack-global-user", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_stack_global"]
    statement := "For every self.find_class (any action) and state: pop the name, pop the module (IndexError each); unless both are exactly str, UnpicklingError('STACK_GLOBAL requires str') with both popped; else self.append looked up, then find_class(module, name), its answer to that list."
    source := "Lib/pickle.py:1671-1676", status := .proven
    prop := ``U.LoadStackGlobalUSpec, thm := some ``U.loadStackGlobalUSpec_proven
    notes := "Wrong functions that fail: swapping module and name; checking types before popping (the stack would keep them); looking self.append up after find_class. " ++ globDiffNote },
  { id := "pickle-get-extension", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.get_extension"]
    statement := "For every self.find_class, code and state: a cached code pushes the cached object and runs nothing; a code missing from copyreg._inverted_registry raises UnpicklingError('EXT specifies code <= 0') for code <= 0, else ValueError('unregistered extension code N'); otherwise find_class(module, name) (its exception propagates, nothing cached), the answer stored in _extension_cache and pushed."
    source := "Lib/pickle.py:1694-1707", status := .proven
    prop := ``U.GetExtensionSpec, thm := some ``U.getExtensionSpec_proven
    notes := "Wrong functions that fail: checking the registry before the cache; caching on failure; raising ValueError for code 0. " ++ globDiffNote },
  { id := "pickle-load-ext", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_ext1", "_Unpickler.load_ext2", "_Unpickler.load_ext4"]
    statement := "For every user file, self.find_class and state: the code is read(1)[0], unpack('<H', read(2)) or the signed unpack('<i', read(4)) (IndexError or struct.error on a bad answer), then get_extension(code)."
    source := "Lib/pickle.py:1679-1691", status := .proven
    prop := ``U.LoadExtSpec, thm := some ``U.loadExtSpec_proven
    notes := "Wrong functions that fail: an unsigned EXT4 code (b'\\xff\\xff\\xff\\xff' is -1: 'EXT specifies code <= 0'); a signed EXT2 code; a big-endian code. " ++ globDiffNote },
  { id := "pickle-instantiate", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler._instantiate"]
    statement := "For every class call, __new__, getattr, %s formatting (each any action) and state: if args is non-empty, or klass is not a type, or hasattr(klass, '__getinitargs__') (AttributeError false, others propagate), klass(*args) with the list's items at the time of the call; a TypeError (any subclass) looks up klass.__name__, formats it, and raises a new TypeError whose args are ('in constructor for NAME: MSG', traceback); other exceptions propagate; else klass.__new__(klass). The value is pushed with self.append looked up after the call."
    source := "Lib/pickle.py:1623-1633", status := .proven
    prop := ``U.InstantiateSpec, thm := some ``U.instantiateSpec_proven
    notes := "Scope: str(err) of a caught exception is its message. Wrong functions that fail: calling __new__ for a type with __getinitargs__; letting the TypeError through (as C does: see pickle-instantiate-typeerror-twin); swallowing hasattr's non-AttributeError exceptions. " ++ globDiffNote },
  { id := "pickle-instantiate-typeerror-twin", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler._instantiate"]
    statement := "As C's instantiate does (Modules/_pickle.c), when klass(*args) raises a TypeError, _instantiate raises that same TypeError."
    source := "twin of Modules/_pickle.c instantiate", status := .refuted
    prop := ``U.InstantiateTypeErrorTwin, thm := some ``U.instantiateTypeErrorTwin_refuted
    bug := some "pickle-py-instantiate-typeerror-args"
    notes := "Counterexample: a class C whose constructor raises TypeError('boom') with one argument: pickle.py raises TypeError('in constructor for C: boom', <traceback>). Bug pickle-py-instantiate-typeerror-args, duplicate of python/cpython#154002 (fixed on main by gh-154003; present in 3.15.2)." },
  { id := "pickle-load-inst", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_inst"]
    statement := "For every user file, self.find_class, callbacks and state: the module line, then the name line, each readline()[:-1].decode('ascii'); find_class(module, name); only then self.pop_mark() (IndexError on an empty metastack), then _instantiate(klass, items)."
    source := "Lib/pickle.py:1635-1639", status := .proven
    prop := ``U.LoadInstSpec, thm := some ``U.loadInstSpec_proven
    notes := "Wrong functions that fail: popping the mark before find_class (a re-entrant load_mark in find_class changes the items); UTF-8 decoding; reading both lines before decoding. " ++ globDiffNote },
  { id := "pickle-load-obj", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_obj"]
    statement := "For every callback and state: self.pop_mark() (IndexError on an empty metastack), args.pop(0) on the popped list (IndexError('pop from empty list') with the mark popped), then _instantiate(cls, args) with the rest."
    source := "Lib/pickle.py:1642-1646", status := .proven
    prop := ``U.LoadObjSpec, thm := some ``U.loadObjSpec_proven
    notes := "Wrong functions that fail: taking the class from the end; leaving the mark on an empty list; passing the class among the arguments. " ++ globDiffNote },
  { id := "pickle-load-appends-any", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_appends"]
    statement := "For every attribute lookup and call (any action: raising, re-entering) and state: self.pop_mark() and self.stack[-1] (IndexError each); list_obj.extend inside try (an AttributeError, any subclass, falls back; others propagate); found, extend(items) with the popped list object, its answer dropped; else list_obj.append (its exception propagates) and append(item) for each item, the list read afresh at every step (a callback that grows or shrinks it is followed), exceptions propagating."
    source := "Lib/pickle.py:1810-1826; Objects/listobject.c listiter_next", status := .proven
    prop := ``U.LoadAppendsSpec, thm := some ``U.loadAppendsSpec_proven
    notes := "Duck-typed over any object, not only list and bytearray (the review of the twin entry found its fallback loop unreachable). Smoke-tested on 3.15.2: an object without extend gets append per item; a SetO without either raises the AttributeError of append. Wrong functions that fail: catching every exception of the extend lookup; calling extend with a tuple copy (the callback sees the list object); snapshotting the items before the loop; not falling back on an AttributeError subclass. " ++ globDiffNote },
  { id := "pickle-load-additems-any", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_additems"]
    statement := "For every attribute lookup and call (any action: raising, re-entering) and state: self.pop_mark() and self.stack[-1] (IndexError each); isinstance(set_obj, set): an instance of set or a subclass without user code, else set_obj.__class__ is looked up (user code: an AttributeError, any subclass, means not a set; any other exception propagates; it may re-enter) and counts when it is a set subclass other than type(set_obj); a set gets set_obj.update(items) through attribute lookup with the popped list object; anything else set_obj.add (an AttributeError propagates) and add(item) for each item, the list read afresh."
    source := "Lib/pickle.py:1843-1851; Objects/abstract.c:2603-2647 (object_isinstance)", status := .proven
    prop := ``U.LoadAdditemsSpec, thm := some ``U.loadAdditemsSpec_proven
    notes := "Smoke-tested on 3.15.2 with direct calls: an object whose __class__ property raises Boom makes load_additems raise Boom; one whose __class__ answers a set subclass gets update([5]); one whose __class__ raises AttributeError gets add(6). Scope: PyType_IsSubtype and the exact-type checks read the MRO (no user code). Wrong functions that fail: isinstance as a pure test (the __class__ property's exception or re-entry is lost); swallowing every exception of the __class__ lookup; looking __class__ up for a set subclass instance (an extra callback); calling set.update directly; trying add on a set; catching the AttributeError of add. " ++ globDiffNote },
  { id := "pickle-load-loop", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load"]
    statement := "For every user file, handler table (any actions) and state: without __init__ UnpicklingError('Unpickler.__init__() was not called by C.__init__()'); else no frame, an empty metastack, a new empty list as self.stack with self.append bound to it, proto 0 (the memo is kept); then each round read(1) (its exception propagates), b'' raises EOFError(), the first byte's handler runs (an unknown byte raises KeyError(byte), not UnpicklingError), a handler exception propagates, _Stop returns its value."
    source := "Lib/pickle.py:1320-1348", status := .proven
    prop := ``U.LoadSpec, thm := some ``U.loadSpec_proven
    notes := "The loop runs on fuel (PyExc.modelFuel is never a Python outcome). Scope: only load_stop raises _Stop; the table is a parameter (self.dispatch may be replaced). The unknown-byte KeyError is the twin difference recorded in pickle-py-unpickler-raw-exceptions. Wrong functions that fail: resetting the memo; raising UnpicklingError for an unknown byte (as C does); continuing on b''; keeping the old stack list. " ++ globDiffNote },
  { id := "pickle-framer-write", pyFile := "Lib/pickle.py"
    pyFns := ["_Framer.write"]
    statement := "For every file write (any action) and state: with a frame the data goes at its end, unless that BytesIO is exported by a running commit_frame (a re-entrant write from the file), which raises BufferError('Existing exports of data: object cannot be re-sized') with nothing written; without a frame self.file_write(data) with its outcome. Pinned runs for each case."
    source := "Lib/pickle.py:238-242; Modules/_io/bytesio.c CHECK_EXPORTS", status := .proven
    prop := ``P.FramerWriteSpec, thm := some ``P.framerWriteSpec_proven
    notes := "Smoke-tested on 3.15.2: a file whose write calls framer.write(b'zz') during commit_frame(force=True) gets BufferError after the header write. Wrong functions that fail: writing through the file when a frame exists; appending to an exported frame; fun _ => error (the pinned writes). " ++ pklDiffNote },
  { id := "pickle-framer-commit", pyFile := "Lib/pickle.py"
    pyFns := ["_Framer.commit_frame"]
    statement := "For every file write (any action: raising, re-entering) and state: no frame, nothing; a frame under 64 KiB without force stays; otherwise the frame is exported during the writes, FRAME + pack('<Q', len) goes to the file in one call when the frame has 4 bytes or more, then the frame's bytes in a second call, then the export is released and a new empty BytesIO is the frame. An exception from either write propagates with the frame kept and the export held by the exception (data lives in commit_frame's frame, which the traceback keeps): writing into the frame raises BufferError until the exception is freed, and appends after; a forced commit of the kept frame still works. Pinned: a forced 6-byte frame writes b'\\x95\\x06' + 7 zero bytes then the 6 bytes; a 3-byte frame only its bytes; unforced, nothing; a re-entrant framer.write gets BufferError; a raising header write leaves the frame exported until the exception is freed."
    source := "Lib/pickle.py:214-236; Modules/_io/bytesio.c (CHECK_EXPORTS)", status := .proven
    prop := ``P.CommitFrameSpec, thm := some ``P.commitFrameSpec_proven
    notes := "Smoke-tested on 3.15.2: with a file whose second write raises, pickle._Pickler(f, 4).dump(None) retried inside the except block raises BufferError('Existing exports of data: object cannot be re-sized'), and so does p.framer.current_frame.write(b'x'); after the except block the retry succeeds. Scope: an exception is freed exactly where the model drops it (a handler that finishes; getattr's default and isinstance's __class__ lookup free the AttributeError they swallow); a stored reference, sys.last_exc or a reference cycle keeps the export. Wrong functions that fail: releasing the export on a raising write (the BufferError pin); never releasing it (the pin after dropErr); one write of header + data (the pinned two-call log); a header below 4 bytes; committing unforced small frames; keeping the old BytesIO (its identity is compared in the difftest); no export (the BufferError run). " ++ pklDiffNote },
  { id := "pickle-dump-retry", pyFile := "Lib/pickle.py"
    pyFns := ["_Framer.commit_frame"]
    statement := "dump(None) at protocol 4 on a file whose second write raises leaves the frame exported by the exception; dump retried inside the except block raises BufferError with nothing written; retried after the exception is freed it writes only N. (PROTO goes into the old frame, which start_framing drops)."
    source := "Lib/pickle.py:209-236, :503-516", status := .proven
    prop := ``P.DumpRetrySpec, thm := some ``P.dumpRetrySpec_proven
    notes := "Pinned runs only (support for pickle-framer-commit and pickle-dump-retry-writes-proto). Smoke-tested on 3.15.2: [b'\\x80\\x04'] then BufferError inside the except block; [b'\\x80\\x04', b'N.'] after it. " ++ pklDiffNote },
  { id := "pickle-dump-retry-writes-proto", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.dump", "_Framer.end_framing", "_Framer.commit_frame"]
    statement := "As in _pickle (which clears its output buffer at each dump and writes the pickle at the end, in one call when no frame reaches 64 KiB), a dump retried on the same pickler after a dump whose file write raised (its exception freed) hands the file PROTO and the protocol first."
    source := "Lib/pickle.py:209-236, :503-516; Modules/_pickle.c:4895-4905, :4979-4985", status := .refuted
    prop := ``P.DumpRetryWritesProto, thm := some ``P.dumpRetryWritesProto_refuted
    bug := some "pickle-py-dump-retry-stale-frame"
    notes := "The failed end_framing leaves current_frame set, so the retry's PROTO goes into that stale frame and start_framing() drops it: the file gets N. with no PROTO (inside the except block the retry raises BufferError instead). _pickle.Pickler writes b'\\x80\\x04N.' on the same retry (3.15.2 probe in the bug record)." },
  { id := "pickle-framer-write-large", pyFile := "Lib/pickle.py"
    pyFns := ["_Framer.write_large_bytes"]
    statement := "For every file write (any action) and state: with a frame commit_frame(force=True) first (its exception propagates); then header and payload in two separate file writes, outside any frame, the payload skipped when the header's write raises. Pinned: a 2-byte frame, header and payload give three writes."
    source := "Lib/pickle.py:244-257", status := .proven
    prop := ``P.WriteLargeSpec, thm := some ``P.writeLargeSpec_proven
    notes := "Wrong functions that fail: concatenating header and payload; writing them into the frame; not committing the frame first (the pinned order). " ++ pklDiffNote },
  { id := "pickle-memoize-user-file", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.memoize"]
    statement := "For every file write (any action: raising, re-entering) and state: self.fast returns at once; an object already in the memo fails the assert (AssertionError()); else idx = len(memo), self.put(idx) through the framer, and only then memo[id(obj)] = idx into the memo the write left (none on an exception). Pinned: p3\\n, q\\x03, \\x94 for index 3 at protocols 0, 1, 4; r\\x00\\x01\\x00\\x00 for 256; index 0 after clear_memo(); a write that clears the memo leaves only the new entry; the assert; fast."
    source := "Lib/pickle.py:518-538, :541-550", status := .proven
    prop := ``P.MemoizeSpec, thm := some ``P.memoizeSpec_proven
    notes := "Smoke-tested on 3.15.2: memoize after three entries writes [b'p3\\n'], [b'q\\x03'], [b'\\x94'] at protocols 0, 1, 4; put(256) is b'r\\x00\\x01\\x00\\x00'. Wrong functions that fail: storing before the write (the clearing write would erase it); reading len(memo) after the write; ignoring fast; skipping the assert. " ++ pklDiffNote },
  { id := "pickle-clear-memo", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.clear_memo"]
    statement := "For every state: self.memo.clear() empties the dict self.memo refers to in place (same object, every reference to it sees it empty), every other dict and the rest of the pickler unchanged; so, for every file write, environment and object, a save(obj) right after it with no frame to commit and no persistent id finds no memo entry and pickles the object anew (never a GET). Pinned: with self.memo rebound by user code to another dict, clear_memo() empties that one and leaves the first."
    source := "Lib/pickle.py:493-501, :562-576", status := .proven
    prop := ``P.ClearMemoSpec, thm := some ``P.clearMemoSpec_proven
    notes := "Smoke-tested on 3.15.2: m = p.memo; p.dump([1]); p.clear_memo() leaves p.memo is m and len(m) == 0. Scope: self.memo is a dict (a user mapping with its own clear is out of scope). Wrong functions that fail: rebinding self.memo = {} (memoId changes, the old dict keeps its entries); clearing every dict; a no-op; resetting fast or proto too. The difftest compares whether self.memo is the first dict and that dict's contents, with callbacks that rebind self.memo and then clear. " ++ pklDiffNote },
  { id := "pickle-dump-user", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.dump", "_Framer.start_framing", "_Framer.end_framing"]
    statement := "For every file write and self.save (any actions) and state: without __init__ PicklingError('Pickler.__init__() was not called by C.__init__()'); from protocol 2 PROTO + pack('<B', proto); self.proto read again, from 4 a new frame; self.save(obj); STOP; end_framing (commit and drop a non-empty frame, leave an empty one). Pinned with a save writing N: protocols 0, 2, 4 give N . / \\x80\\x02 N . / \\x80\\x04 then N. as one unheaded frame, as pickle._dumps(None, p) does."
    source := "Lib/pickle.py:206-212, :503-516", status := .proven
    prop := ``P.DumpSpec, thm := some ``P.dumpSpec_proven
    notes := "Smoke-tested on 3.15.2: pickle._dumps(None, 0/2/4) = b'N.', b'\\x80\\x02N.', b'\\x80\\x04N.'. Wrong functions that fail: framing from protocol 2; reading proto once (a PROTO write that sets proto 4 starts a frame in both the model and CPython); a FRAME header on a 2-byte frame; dropping an empty frame in end_framing. " ++ pklDiffNote },
  { id := "pickle-save-pers", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_pers"]
    statement := "For every self.save, str (any actions), file write and state: with self.bin, self.save(pid, save_persistent_id=False) then BINPERSID; else str(pid), its ASCII encoding and PERSID + it + newline inside one try, a UnicodeEncodeError (any subclass) from any of them becoming PicklingError('persistent IDs in protocol 0 must be ASCII strings'), other exceptions propagating. Pinned: 'ab' writes Pab\\n, 'é' raises, binary saves before Q."
    source := "Lib/pickle.py:640-650", status := .proven
    prop := ``P.SavePersSpec, thm := some ``P.savePersSpec_proven
    notes := "Smoke-tested on 3.15.2: a persistent_id returning 'ab' at protocol 0 dumps as [b'Pab\\n', b'.']. Wrong functions that fail: catching only the encode step (a file write raising UnicodeEncodeError); catching every exception; saving with persistent ids on. " ++ pklDiffNote },
  { id := "pickle-save-dispatch", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save"]
    statement := "For every file write, persistent_id, save_pers, reducer_override, dispatch entry, dispatch table, attribute lookup, reduction call, len, unpacking, save_reduce and save_global (any actions: raising, re-entering) and state: commit_frame(); the persistent id (non-None to save_pers only); the memo (self.get through the framer); getattr(self, 'reducer_override') read in the state persistent_id left, called with the object; type(obj) and self.dispatch read in the state reducer_override left; by type: the exact type's dispatch entry, the dispatch table's reduction, save_global for a class with a type-subclass metaclass, __reduce_ex__(self.proto), __reduce__(), else PicklingError(\"Can't pickle <_T(type(obj))> object\"); the reduce value: a str (isinstance, whose __class__ lookup may run user code) to save_global(obj, rv), else inside a try that adds the note 'when serializing <_T(obj)> object': not a tuple, a length outside 2-6, else save_reduce(*rv, obj=obj). Pinned runs on a concrete environment, including a persistent_id that sets self.reducer_override (called in the same save) and a reducer_override that assigns the object's class (dispatched on the new class)."
    source := "Lib/pickle.py:562-634; Objects/abstract.c:2603-2647", status := .proven
    prop := ``P.SaveSpec, thm := some ``P.saveSpec_proven
    notes := "Smoke-tested on 3.15.2: __reduce_ex__ returning 5 or (1,) raises the two PicklingErrors with __notes__ ['when serializing Y object']; a persistent_id that sets self.reducer_override on a Y makes the same save call it (C does not: pickle-save-ro-read-once-per-dump). Scope: reducer_override and dispatch_table are plain attributes; _T is a parameter (classes by identity); the dispatch entries, save_pers, save_reduce and save_global are the methods' own rows. Wrong functions that fail: checking the memo before persistent_id; passing proto read before reducer_override ran; a note on the str check's exception (outside the try); a note on the Can't pickle error; trying __reduce__ when __reduce_ex__ raises a non-AttributeError; isinstance as a pure test; reading reducer_override before commit_frame/persistent_id, or once per dump (the pidSetsRo pin); reading type(obj) before reducer_override (the roSetsCls pin). " ++ pklDiffNote },
  { id := "pickle-save-no-reduce-message", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save"]
    statement := "With no dispatch entry, no dispatch-table entry, not a class, and neither __reduce_ex__ nor __reduce__ found, pickle._Pickler.save raises PicklingError(\"Can't pickle <name of type(obj)> object\"), as the C pickler does."
    source := "Lib/pickle.py:585, :612; Modules/_pickle.c:4802-4803", status := .refuted
    prop := ``P.SaveNoReduceMessage, thm := some ``P.saveNoReduceMessage_refuted
    bug := some "pickle-py-save-no-reduce-names-metaclass"
    notes := "The Python save() formats _T(t) with t = type(obj), naming the metaclass: an X instance gives \"Can't pickle type object\", C gives \"Can't pickle X object\" (3.15.2 probe in the bug record)." },
  { id := "pickle-save-ro-read-once-per-dump", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save"]
    statement := "As in _pickle, which reads reducer_override once when dump() starts and keeps it until the dump ends, a save that starts with no reducer_override behaves as if there were none throughout, even when persistent_id sets self.reducer_override."
    source := "Lib/pickle.py:572-580; Modules/_pickle.c:4888-4893, :4716-4721, :4925", status := .refuted
    prop := ``P.SaveRoReadOncePerDump, thm := some ``P.saveRoReadOncePerDump_refuted
    bug := some "pickle-py-save-reads-hooks-per-save"
    notes := "The Python save() looks up self.reducer_override (and self.persistent_id) on every call, so a hook set mid-dump is called at once; _pickle caches both at the start of dump(). 3.15.2 probe in the bug record: a persistent_id that sets reducer_override on its second call gives four reducer_override calls in pickle._Pickler and none in pickle.Pickler." },
  { id := "pickle-save-reduce", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_reduce"]
    statement := "For every self.save, _batch_appends, _batch_setitems, file write and every answer of user code (callable, isinstance, getattr, ==, repr, iter/next of args, indexing, slicing, building the partial; any action: raising, re-entering) and state: the exact outcome of save_reduce, every branch stated for all inputs with its literal messages and notes: not callable before not a tuple (neither noted); func.__name__ compared with '__newobj_ex__' then '__newobj__' only from protocol 2 (self.proto read at each test); __newobj_ex__: cls, args, kwargs = args (iter, at most four next calls; 'not enough values to unpack (expected 3, got i)', 'too many values to unpack (expected 3, got n)' for an exact tuple and 'too many values to unpack (expected 3)' for a tuple subclass), then hasattr(cls, '__new__') ('first argument to __newobj_ex__() has no __new__') and obj.__class__ ('first argument to __newobj_ex__() must be <repr(obj.__class__)>, not <repr(cls)>', __class__ looked up again), then at protocol >= 4 save(cls) (note 'when serializing <_T(obj)> class'), save(args), save(kwargs) (one note '... __new__ arguments') and NEWOBJ_EX, below 4 the partial, save(partial) (note '... reconstructor'), save(()) (no note) and REDUCE; __newobj__: args[0], the same two checks with '__newobj__()', args[1:], save(cls) ('... class'), save(rest) ('... __new__ arguments'), NEWOBJ; otherwise save(func) ('... reconstructor'), save(args) ('... reconstructor arguments'), REDUCE; then POP + get for an object already memoized, else memoize; _batch_appends, _batch_setitems; the state: save(state) ('... state') and BUILD, or save(setter) ('... state setter'), save(obj) (no note), save(state) ('... state'), TUPLE2, REDUCE, POP."
    source := "Lib/pickle.py:652-781; Python/ceval.c:2358-2427", status := .proven
    prop := ``P.SaveReduceSpec, thm := some ``P.saveReduceSpec_proven
    notes := "rGetOpt and withNote are restated literally, and pinned on R2: a __name__ (or cls.__new__) lookup raising RuntimeError propagates (smoke-tested on 3.15.2: a __name__ property raising RuntimeError, a metaclass whose __new__ lookup raises, both propagate unnoted), and the note reads _T(obj) after the failing save (a save that assigns obj.__class__ = Y gives 'when serializing Y reconstructor arguments' on 3.15.2), so a Python 2 hasattr swallowing every exception, or formatting _T before the save, fails. Smoke-tested on 3.15.2: save_reduce(5, ()) and (len, [1]) raise the two PicklingErrors; (newobj, (Y,), obj=y) at protocol 2 writes c__main__\\nY\\nq\\x00)\\x81q\\x01; (newobj, (int,)) gives \"first argument to __newobj__() must be <class '__main__.Y'>, not <class 'int'>\"; newobj_ex with cls lacking __new__ / of the wrong class says __newobj_ex__(); newobj_ex at protocol 4 ends )}\\x94\\x92\\x94, at 2 and 3 goes through functools.partial; a 2-tuple to newobj_ex gives ValueError('not enough values to unpack (expected 3, got 2)'), an exact 4-tuple '(expected 3, got 4)', a tuple subclass of 5 items '(expected 3)' after 4 iterations; a state_setter ends \\x86R0. Scope: repr of the classes is a parameter (classes by identity); the partial's construction is one user action. Wrong functions that fail (each changes an equation or a pin): '__newobj__()' in the __newobj_ex__ messages (the rCheckCls __newobj_ex__ equation and the two __newobj_ex__ message pins); dropping the 'class' or '__new__ arguments' note in the __newobj_ex__ branch (the protocol 4 note pins) or the 'reconstructor' note on save(func) or on save(partial) (the plain and protocol 3 pins); 'got n' for a tuple subclass, or reading all its items (the 45 pin: four next logs); noting save(()) (the protocol 3 save(()) pin); NEWOBJ_EX at protocol 3 (the protocol 3 success pin); the tuple check before the callable check; one note for func and args; NEWOBJ at protocol 1; memoizing before REDUCE; noting save(obj) in the setter path; looking obj.__class__ up once for the message; comparing __name__ below protocol 2. Difftest op save_reduce: funcs Red, OC (scripted __name__: '__newobj__', '__newobj_ex__', 'f', a class, missing), the class O, non-callables; args exact tuples of 0-7 items, (cls, args, kwargs), tuple subclasses of 2, 3 and 5 items whose __iter__ runs a scripted next (log, raise, re-enter, e.g. proto = 4 between unpacking and the protocol test), an O whose __class__ is scripted, an int; state, listitems, dictitems, state_setter, obj None or O; obj.__class__ and __new__ scripted; addresses stripped from repr. " ++ pklDiffNote },
  { id := "pickle-save-tuple", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_tuple"]
    statement := "For every self.save and file write (any action: raising, re-entering, rebinding self.memo, changing self.bin) and state: the exact outcome of save_tuple on an exact tuple, restated with its opcodes: () is EMPTY_TUPLE when self.bin else MARK TUPLE; 1-3 items from protocol 2 are saved (each failure noted 'when serializing <_T(obj)> item i') then TUPLE1/2/3 and memoize, or POP * n + get when the dict self.memo referred to on entry now holds the tuple; otherwise MARK, the items, TUPLE and memoize, or POP_MARK + get (self.bin read after the items) / POP * (n+1) + get. Pinned per protocol: (t at 0, ) from 1, \\x85q\\x00 at 2, (...tq\\x00 at 1 and for 4 items at 2, p0\\n as the memo write at 0, 000h\\x07, (...1h\\x07 and (...0000g7\\n for a tuple its items memoized, the note on item 1 with nothing more written."
    source := "Lib/pickle.py:959-1014", status := .proven
    prop := ``P.SaveTupleSpec, thm := some ``P.saveTupleSpec_proven
    notes := "Smoke-tested on 3.15.2 by the difftest (exact tuples of 0, 1, 3, 4 items at protocols 0-5, the tuple already in the memo, save raising or re-entering: proto = 4, self.memo = {}, clear_memo). Scope: obj is an exact tuple (what dispatch[tuple] receives); save and write keep their bound values. Wrong functions that fail: checking the current self.memo instead of the one bound on entry (the difftest's save re-entering with self.memo = {}); noting the item index from 1 (the item 1 pin); TUPLE3 for 4 items at protocol 2 (the 4-item pin); POP_MARK at protocol 0 (the protocol 0 recursive pin); fun _ => error (every success pin). " ++ pklDiffNote },
  { id := "pickle-save-list", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_list"]
    statement := "For every file write, self._batch_appends and state: save_list writes EMPTY_LIST when self.bin else MARK LIST, memoizes, then calls self._batch_appends(obj, obj); pinned: ], q\\x00, _batch_appends(5, 5) at protocol 2; (l, p0\\n at 0."
    source := "Lib/pickle.py:1018-1025", status := .proven
    prop := ``P.SaveListSpec, thm := some ``P.saveListSpec_proven
    notes := "Wrong functions that fail: memoizing after _batch_appends (the call order in the pin); EMPTY_LIST at protocol 0; passing the items as obj (the (5, 5) arguments are the same object here, so the difftest's lists show it); fun _ => error. Difftest op save_list over lists of 0, 1, 3, 5 items, already memoized or not (AssertionError from memoize). " ++ pklDiffNote },
  { id := "pickle-batch-appends", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler._batch_appends"]
    statement := "For every self.save, file write, iterator (iter and next: any action, including yielding again after StopIteration) and state, at any fuel: the exact outcome of _batch_appends: self.bin read once; protocol 0 is save(x) (noted 'item i') and APPEND per item; otherwise batched(items, self._BATCHSIZE) (n < 1: ValueError('n must be at least one') before iter), a batch of one is save + APPEND (noted 'item start'), a longer one MARK, the items (noted with their index across batches), APPENDS; a batch is read eagerly, an iterator error propagates unnoted, and a short batch does not end the loop (batched calls next again). Pinned per protocol on C1."
    source := "Lib/pickle.py:1031-1065; Modules/itertoolsmodule.c:138-250", status := .proven
    prop := ``P.BatchAppendsSpec, thm := some ``P.batchAppendsSpec_proven
    notes := "cNote is restated literally and pinned on C2, whose failing save(13) assigns obj.__class__ and whose _T reads the state: the note is 'when serializing U item 3' at protocols 0 and 2 (smoke-tested on 3.15.2: 'when serializing Y item 3' after obj.__class__ = Y in save), so formatting _T(obj) before the save fails. Smoke-tested on 3.15.2 by the difftest (lists, a 4-tuple and a scripted iterator that runs code, raises, re-enters and yields after a StopIteration; _BATCHSIZE 0, 1, 2, 3, 1000). Wrong functions that fail: stopping after a short batch (the resume pin: 20 then 21); a batch of one written as MARK..APPENDS (the single-item pin); restarting the index at each batch (the 'item 3' pin); checking _BATCHSIZE after iter (bs 0 pin: no iteration); noting iterator errors (the RuntimeError pin); fun _ => error. " ++ pklDiffNote },
  { id := "pickle-save-dict", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_dict"]
    statement := "For every file write, self._batch_setitems and state: save_dict writes EMPTY_DICT when self.bin else MARK DICT, memoizes, then calls self._batch_setitems(obj.items(), obj); pinned: }, q\\x00, _batch_setitems(<view>, 5) at protocol 2; (d, p0\\n at 0."
    source := "Lib/pickle.py:1067-1074", status := .proven
    prop := ``P.SaveDictSpec, thm := some ``P.saveDictSpec_proven
    notes := "Scope: obj.items() of the exact dict dispatch[dict] receives runs no user code (a new view). Wrong functions that fail: passing obj instead of obj.items() (the 99 view in the pin; the difftest sees a new object); memoizing after the items; EMPTY_DICT at protocol 0; fun _ => error. " ++ pklDiffNote },
  { id := "pickle-batch-setitems", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler._batch_setitems"]
    statement := "For every self.save, file write, repr, iterator and item (any action) and state, at any fuel: the exact outcome of _batch_setitems: protocol 0 is k, v = item, save(k) (no note), save(v) (noted 'item <repr(k)>', formatted in the except: a raising repr replaces the exception), SETITEM per pair; otherwise batched pairs: a batch of one SETITEM, a longer one MARK ... SETITEMS; the unpacking gives 'not enough values to unpack (expected 2, got i)', 'too many values to unpack (expected 2, got n)' for an exact list/tuple/dict and '(expected 2)' otherwise; _BATCHSIZE < 1 gives 'n must be at least one'. Pinned per protocol on C1."
    source := "Lib/pickle.py:1078-1113; Modules/itertoolsmodule.c:138-250; Python/ceval.c:2358-2427", status := .proven
    prop := ``P.BatchSetitemsSpec, thm := some ``P.batchSetitemsSpec_proven
    notes := "Smoke-tested on 3.15.2 by the difftest (dict item views, lists of pairs with a 3-tuple, a scripted iterator yielding pairs and resuming after StopIteration, a key whose repr runs code or raises; _BATCHSIZE 0-3, 1000). Wrong functions that fail: noting a failing save(k) (the key pin: no note); repr(k) before the failure or str(k) (the 'r40' note); unpacking all pairs of a batch before saving (the 3-tuple pin's log has the first pair's saves); 'got n' for a non-exact sequence (the 34 pin); fun _ => error. " ++ pklDiffNote },
  { id := "pickle-save-set", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_set"]
    statement := "For every self.save, self.save_reduce, file write, iterator and state, at any fuel: below protocol 4 save_set is self.save_reduce(set, (list(obj),), obj=obj); otherwise EMPTY_SET, memoize, and per batch of batched(obj, self._BATCHSIZE): MARK, the items (one note 'element' for the batch; the batch is read outside the try), ADDITEMS (a batch of one included). Pinned on C1 at protocols 3 and 4."
    source := "Lib/pickle.py:1115-1134; Modules/itertoolsmodule.c:138-250", status := .proven
    prop := ``P.SaveSetSpec, thm := some ``P.saveSetSpec_proven
    notes := "Scope: list(obj) of the exact set runs no user code; the set's items in iteration order are a function of the state. Wrong functions that fail: APPEND-style single batches (the batch-of-one pin ends with \\x90); noting an iterator error (the RuntimeError pin); a per-item index in the note; the reduction at protocol 4; fun _ => error. Difftest op save_set: {200, 201, 202} and set() at protocols 0-5. " ++ pklDiffNote },
  { id := "pickle-save-frozenset", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_frozenset"]
    statement := "For every self.save, self.save_reduce, file write, iterator and state, at any fuel: below protocol 4 save_frozenset is self.save_reduce(frozenset, (list(obj),), obj=obj); otherwise MARK, then iter/next/save of every item inside one try (an iteration error is noted 'element' too), then POP_MARK + get when self.memo now holds it, else FROZENSET and memoize. Pinned on C1 at protocols 3 and 4."
    source := "Lib/pickle.py:1137-1161", status := .proven
    prop := ``P.SaveFrozensetSpec, thm := some ``P.saveFrozensetSpec_proven
    notes := "Wrong functions that fail: leaving the iteration outside the try (the RuntimeError pin carries the note); FROZENSET for a frozenset its items memoized (the 1h\\x07 pin); memoizing before FROZENSET; fun _ => error. Difftest op save_frozenset: frozenset({200, 201, 202}) and frozenset(), in the memo or not, at protocols 0-5. " ++ pklDiffNote },
  { id := "pickle-persistent-id-default", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.persistent_id"]
    statement := "For every file write, environment, object and state: with the default persistent_id (return None), save(obj) behaves exactly as save(obj, save_persistent_id=False): save_pers never runs and nothing else changes; a persistent_id answering another object sends it to save_pers alone."
    source := "Lib/pickle.py:562-570, :636-638", status := .proven
    prop := ``P.PersistentIdSpec, thm := some ``P.persistentIdSpec_proven
    notes := "Smoke-tested on 3.15.2: pickle._Pickler(f, 2).persistent_id(object()) is None. Wrong functions that fail: returning the object (save would go to save_pers: the pinned run's path); raising; touching the memo or the frame (the equality with save_persistent_id=False). The difftest's pickler without a persistent_id override runs the default. " ++ pklDiffNote },
  { id := "pickle-save-float", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_float"]
    statement := "For every file write, float and state: with self.bin BINFLOAT + pack('>d', obj) (the binary64 bits big-endian) through the framer, else FLOAT + repr(obj) + newline. Pinned: 1.5 and -0.0 binary."
    source := "Lib/pickle.py:853-857; Objects/floatobject.c:338-354 (repr)", status := .proven
    prop := ``P.SaveFloatSpec, thm := some ``P.saveFloatSpec_proven
    notes := "Smoke-tested on 3.15.2: pickle._dumps(1.5, 1) = b'G?\\xf8' + 6 zero bytes + b'.', -0.0 gives b'G\\x80' + 7 zero bytes. Wrong functions that fail: little-endian bits; text at protocol 1; dropping the sign of -0.0. " ++ pklDiffNote },
  { id := "pickle-load-append-any", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_append"]
    statement := "For every object's append (any action: raising, re-entering) and state: with stack = self.stack, pop the value (IndexError), read stack[-1] (IndexError), call its append(value) and drop the answer; its exception propagates with the value popped."
    source := "Lib/pickle.py:1803-1807", status := .proven
    prop := ``U.LoadAppendSpec, thm := some ``U.loadAppendSpec_proven
    notes := "Duck-typed: any object with append, not only list (C's do_append takes a list fast path, a different twin). Wrong functions that fail: pushing the value back on error; calling extend; appending to the metastack's list. " ++ unpDiffNote },
  { id := "pickle-save-bytes", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_bytes", "_Pickler._save_bytes_no_memo"]
    statement := "For every self.save_reduce, self._save_bytes_no_memo, file write, bytes object and state: below protocol 3 save_bytes is self.save_reduce(bytes, (), obj=obj) for b'' and self.save_reduce(codecs.encode, (str(obj, 'latin1'), 'latin1'), obj=obj) otherwise; from 3 self._save_bytes_no_memo(obj) then self.memoize(obj); _save_bytes_no_memo asserts proto >= 3, writes SHORT_BINBYTES to 255 bytes, BINBYTES8 outside the frame past 0xffffffff from protocol 4, BINBYTES outside the frame from 64 KiB (pack('<I') raising struct.error past 0xffffffff), else BINBYTES in one write. Pinned at protocols 2, 3, 4 with the bytes written."
    source := "Lib/pickle.py:860-883", status := .proven
    prop := ``P.SaveBytesSpec, thm := some ``P.saveBytesSpec_proven
    notes := "Smoke-tested on 3.15.2: save_reduce gets (bytes, ()) and (codecs.encode, ('ab', 'latin1')) at protocol 2; b'ab' gives [b'C\\x02ab', b'q\\x00'] at 3 and [.., b'\\x94'] at 4; 256 bytes start b'B\\x00\\x01\\x00\\x00'; _save_bytes_no_memo at 2 raises AssertionError(). Wrong functions that fail: the reduction at protocol 3 (pin); no memoize (pin); swapping the codecs.encode args (pin); a 1-byte length at 256 (pin); calling no_memo after a raising one (the empty log pin). Difftest op save_bytes (b'', b'ab', 300 bytes, b'\\xe9' whose latin-1 str is the cached one-character str, 70000 bytes, with frames, memo entries that trip the assert, re-entering writes): " ++ pklDiffNote },
  { id := "pickle-save-bytearray", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_bytearray", "_Pickler._save_bytearray_no_memo"]
    statement := "For every self.save_reduce, self._save_bytearray_no_memo, file write, bytearray and state: below protocol 5 save_bytearray is self.save_reduce(bytearray, (), obj=obj) when empty, else self.save_reduce(bytearray, (bytes(obj),), obj=obj); from 5 self._save_bytearray_no_memo(obj) then self.memoize(obj); _save_bytearray_no_memo asserts proto >= 5 and writes BYTEARRAY8 + pack('<Q', n), with the bytearray itself (read when write gets it) outside the frame from 64 KiB, else in one write. Pinned at protocols 4 and 5."
    source := "Lib/pickle.py:886-904", status := .proven
    prop := ``P.SaveBytearraySpec, thm := some ``P.saveBytearraySpec_proven
    notes := "Smoke-tested on 3.15.2: (bytearray, (b'ab',)) and (bytearray, ()) at 4; [b'\\x96\\x02' + 7 zero bytes + b'ab', b'\\x94'] at 5. Wrong functions that fail: the reduction at 5 (pin); bytearray(obj) instead of bytes(obj) as the argument (the difftest's identity of the copy: the cached one-byte bytes); no memoize (pin); fun _ => error. Difftest op save_bytearray: " ++ pklDiffNote },
  { id := "pickle-save-str", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_str"]
    statement := "For every file write, str and state: with self.bin the UTF-8 (surrogatepass) bytes as SHORT_BINUNICODE (to 255 bytes from protocol 4), BINUNICODE8 outside the frame (past 0xffffffff from 4), BINUNICODE outside the frame (from 64 KiB; pack('<I') raises past 0xffffffff) or BINUNICODE in one write; else UNICODE, the text with backslash, NUL, newline, CR and \\x1a replaced by \\uXXXX, encoded raw-unicode-escape, and a newline; then self.memoize(obj). Pinned with surrogates, astral characters and every escaped character."
    source := "Lib/pickle.py:936-956; Objects/unicodeobject.c (raw-unicode-escape)", status := .proven
    prop := ``P.SaveStrSpec, thm := some ``P.saveStrSpec_proven
    notes := "Scope: no recursion bound here (the codec lookup's Python frames on first use are not visible). Smoke-tested on 3.15.2: protocol 0 'a\\\\\\n\\0\\r\\x1a\\u20ac\\U0001f600\\ud800\\xe9' writes b'Va\\\\u005c\\\\u000a\\\\u0000\\\\u000d\\\\u001a\\\\u20ac\\\\U0001f600\\\\ud800\\xe9\\n' then b'p0\\n'. Wrong functions that fail: escaping only backslash and newline (pin); SHORT_BINUNICODE at protocol 3 (pin); strict UTF-8 on surrogates (pin); memoizing before the write (the raising-write pin). Difftest op save_str ('', the escape string, 300 chars, 40000 x '\\xe9' = 80000 bytes, 'ab'): " ++ pklDiffNote },
  { id := "pickle-save-picklebuffer", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_picklebuffer"]
    statement := "For every PickleBuffer view, buffer_callback, no_memo methods, file write and state: below protocol 5 PicklingError('PickleBuffer can only be pickled with protocol >= 5'); obj.raw() (its error propagates); in the with block a non-contiguous view raises PicklingError; in_band = bool(self._buffer_callback(obj)) when set; in band the copy goes to _save_bytes_no_memo (read-only) or _save_bytearray_no_memo then memoize; out of band NEXT_BUFFER and, read-only, READONLY_BUFFER; leaving the with releases the view, its error replacing the body's."
    source := "Lib/pickle.py:908-932", status := .proven
    prop := ``P.SavePicklebufferSpec, thm := some ``P.savePicklebufferSpec_proven
    notes := "Smoke-tested on 3.15.2 (read-only and writable, no callback, callback False, callback 1). The non-contiguous branch is unreachable from a real PickleBuffer (raw() raises BufferError first) but is mirrored. Wrong functions that fail: READONLY_BUFFER for a writable view (pin); in band when the callback says False (pin); no release on error (the release-log pin); calling the callback below protocol 5. Difftest op save_picklebuffer (read-only, writable, released, 70000 bytes; callback scripted to answer 0/1, raise or re-enter): " ++ pklDiffNote },
  { id := "pickle-T", pyFile := "Lib/pickle.py"
    pyFns := ["_T"]
    statement := "For every class, __module__ object, comparison and __format__, and state: type(obj).__module__ compared with None, 'builtins', '__main__' in that order, stopping at the first equal one (a raising comparison propagates), gives __qualname__; otherwise format(module) + '.' + __qualname__."
    source := "Lib/pickle.py:422-427", status := .proven
    prop := ``P.TSpec, thm := some ``P.tSpec_proven
    notes := "Scope: classes by identity with a str __qualname__. Smoke-tested on 3.15.2: a __module__ whose __eq__ logs sees None, 'builtins', '__main__' in order and gives 'mod.Q'; one raising at 'builtins' propagates after two comparisons. Wrong functions that fail: skipping '__main__' (pin Q53); module.qualname always (pin); str(module) instead of format (difftest: __format__ answers 'mm'); reading type(obj) once at import (the cls5 pin). Difftest op T (a class with a scripted __module__, None, float, O and O2, __module__ None and 'mymod'): " ++ pklDiffNote },
  { id := "pickle-load-build", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_build"]
    statement := "For every user object (getattr, calls, isinstance(x, tuple), len, unpacking, truth tests, iteration, d[k] = v, setattr: each any action that may raise or re-enter) and state, at any fuel: stack = self.stack; state = stack.pop() (IndexError 'pop from empty list'); inst = stack[-1] (IndexError 'list index out of range'); getattr(inst, '__setstate__', _NoValue) swallows only AttributeError; found: setstate(state) and return; else a 2-tuple state (isinstance, then len == 2) is unpacked into state, slotstate; a true state's items() go into inst.__dict__ (sys.intern, read when that part starts, applied to exact str keys only); a true slotstate's items() are set with setattr."
    source := "Lib/pickle.py:1854-1875", status := .proven
    prop := ``U.LoadBuildSpec, thm := some ``U.loadBuildSpec_proven
    notes := "Smoke-tested on 3.15.2: empty stack IndexError('pop from empty list'), one item IndexError('list index out of range'), a __setstate__ property raising RuntimeError propagates, ({'a': 31, 33: 34}, {'b': 34}) sets 'a' (str) and 33 (int) through a dict subclass __dict__ then setattr 'b', a 3-tuple state is not split ('tuple' object has no attribute 'items'). Wrong functions that fail: hasattr-style swallowing of every exception (the RuntimeError pin); interning non-str keys (the 33 pin); splitting 3-tuples (pin); reading sys.intern per key (the proto-7 pin reads it once); peeking state instead of popping (the stack pin). Difftest difftest/pickle_bld_diff.py op build (scripted objects whose __getattribute__, __call__, __bool__, __setattr__, __iter__ log and may pop/push/replace self.stack or rebind sys.intern, and raise AttributeError, a subclass, KeyError or RuntimeError; a scripted __dict__; pair lists with str, int and object keys and 1- or 3-item entries; tuples (O2, O3) and (O2, O3, O4)): 3.15.2 seeds 1, 2, 3 each 17000/17000 (all ops)." },
  { id := "pickle-load-readonly-buffer", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.load_readonly_buffer"]
    statement := "For every memoryview, release and state: buf = self.stack[-1] (IndexError 'list index out of range'); memoryview(buf) (its TypeError or __buffer__ error propagates); inside the with, a writable view is replaced by m.toreadonly() on the list self.stack names after the call (IndexError 'list assignment index out of range' when emptied); leaving the with releases the view, its error replacing the body's."
    source := "Lib/pickle.py:1545-1549", status := .proven
    prop := ``U.LoadReadonlyBufferSpec, thm := some ``U.loadReadonlyBufferSpec_proven
    notes := "Smoke-tested on 3.15.2: bytes stays (read-only view), a bytearray becomes a read-only memoryview, an int raises TypeError('memoryview: a bytes-like object is required, not 'int''), an empty stack IndexError. A __release_buffer__ error is unraisable (it does not propagate), found by the difftest and stated in RBEnv.release. Wrong functions that fail: replacing read-only views too (the stack pin); not releasing (the rel pin); reading self.stack before toreadonly (the proto-8 pin). Difftest op rob (bytes, bytearray, int, an object whose __buffer__ and __release_buffer__ are scripted and may pop the stack): 3.15.2 seeds 1, 2, 3 each 17000/17000 (all ops of difftest/pickle_bld_diff.py)." },
  { id := "pickle-unpickler-init", pyFile := "Lib/pickle.py"
    pyFns := ["_Unpickler.__init__", "_load", "_loads"]
    statement := "For every file, buffers, iter, load() and state: __init__ runs iter(buffers) unless buffers is None, then looks up file.readline, then file.read, then sets memo = {} and proto = 0 and stores encoding, errors and fix_imports as given (any objects); _load is __init__ then load(); _loads raises TypeError(\"Can't load pickle from unicode string\") for a str before anything runs, else io.BytesIO(s) (its TypeError propagates), __init__ and load() over those bytes."
    source := "Lib/pickle.py:1272-1321, 1904-1915", status := .proven
    prop := ``U.UnpicklerInitSpec, thm := some ``U.unpicklerInitSpec_proven
    notes := "Smoke-tested on 3.15.2: U(f, buffers=5) raises TypeError before f.readline is looked up; a file without readline raises AttributeError at readline, one with only readline at read; fix_imports/encoding/errors 40, 41, 42 are stored as given; _loads('x', buffers=5) is the unicode TypeError (no iter); _loads(5) TypeError('a bytes-like object is required, not 'int''); _loads(b'') EOFError. Wrong functions that fail: read looked up before readline (the AttributeError pin); iter after the file lookups (the log pin); coercing fix_imports to bool (the stored 40); _loads checking bytes before str. load() itself is pickle-load (its own row). Difftest ops init and loads of difftest/pickle_bld_diff.py (files with scripted readline/read lookups, buffers None, 5 or a scripted iterable, data str/bytes/bytearray/int with SHORT_BINBYTES, MARK, BINBYTES, STOP and truncated streams): 3.15.2 seeds 1, 2, 3 each 17000/17000." },
  { id := "pickle-whichmodule", pyFile := "Lib/pickle.py"
    pyFns := ["whichmodule"]
    statement := "For every object, module, getattr, repr, __import__, str(exc), format and state: getattr(obj, '__module__', None) (only AttributeError gives None); '<locals>' in name.split('.') raises PicklingError('Can't pickle local object ' + repr(obj)); a None module scans a snapshot of sys.modules in order, skipping '__main__', '__mp_main__' and None modules, returning the first key whose module has obj along the dotted path (an AttributeError skips the module, anything else propagates), else falls back to '__main__'; then __import__(module_name, level=0) and sys.modules[module_name] (ImportError, ValueError, KeyError become PicklingError(\"Can't pickle {obj!r}: {exc!s}\")); the dotted lookup on that module returns module_name when it is obj, raises 'it's not found as {module_name}.{name}' on AttributeError, else 'it's not the same object as {module_name}.{name}'."
    source := "Lib/pickle.py:331-370", status := .proven
    prop := ``P.WhichmoduleSpec, thm := some ``P.whichmoduleSpec_proven
    notes := "Scope: name is a str; sys.modules keys are exact strs; exceptions without __context__. Smoke-tested on 3.15.2 with sys.modules replaced by {'__main__', 'nn': None, 'xx': a module whose __getattr__ logs and raises AttributeError (RuntimeError for 'e'), 'mm', 'builtins'}: f with __module__ None is found in 'mm' after one lookup on 'xx' (also via 'a.b'); 'a.<locals>.f' raises the local-object error with no lookup; 'e' propagates RuntimeError('boom'); 'z' falls back to __main__ and raises 'it's not found as __main__.z'; an object with __module__ 'pickle' gets 'it's not the same object as pickle.dumps' and 'it's not found as pickle.nosuch'; 'no_such_mod_q' gives \"Can't pickle ...: No module named 'no_such_mod_q'\". Wrong functions that fail: checking '<locals>' before the __module__ lookup (the log pin); importing during the scan (the log pin has no import); swallowing every exception in the scan (the RuntimeError pin); 'not found' for a different object (pin); skipping the __main__ fallback (pin). Not difftested (pinned runs and the smoke test only)." },
  { id := "pickle-pickler-init", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.__init__"]
    statement := "For every protocol object (None, int, bool, float, or any object whose comparisons with 0, 1, 3, 5 and int() are actions that may raise and re-enter), fix_imports object, buffer_callback, file.write lookup and state: None is 5; protocol < 0 gives 5; else not 0 <= protocol <= 5 (protocol <= 5 only when 0 <= protocol held) raises ValueError('pickle protocol must be <= 5'); a buffer_callback with protocol < 5 raises ValueError('buffer_callback needs protocol >= 5') before the file is touched; file.write is looked up (only AttributeError becomes TypeError(\"file must have a 'write' attribute\")); then the framer and a new memo dict, proto = int(protocol), bin = protocol >= 1, fast = 0 and fix_imports = the object fix_imports when it is false, else protocol < 3. For every int protocol: above 5 the ValueError with nothing run; 0 <= i < 5 with a callback the buffer ValueError; otherwise proto 5 (negative) or i, bin = proto >= 1, the new dict, fix_imports as above."
    source := "Lib/pickle.py:436-491", status := .proven
    prop := ``P.InitSpec, thm := some ``P.initSpec_proven
    notes := "Scope: an object protocol's comparisons answer bools and its int() is non-negative. The C twin's differences on float and huge protocols are pickle-protocol-float and pickle-protocol-long-overflow. Smoke-tested on 3.15.2: _Pickler(f, 6) and (f, nan) ValueError; (f, -1).proto 5; (f, 2.5) proto 2, bin True; (f, '2') TypeError \"'<' not supported between instances of 'str' and 'int'\"; (f, None, buffer_callback=1) accepted; (f, 4, buffer_callback=1) ValueError; (5, 2) TypeError(\"file must have a 'write' attribute\"); (5, 7) ValueError first; fix_imports=0 stored as 0, [1] at 2 True and at 3 False; a True protocol gives proto 1. Wrong functions that fail: looking file.write up before the buffer_callback check (the empty-log pin); int(protocol) before the file lookup (the object-22 pin with no write gives TypeError, not 'no int'); storing bool(fix_imports) instead of the object (the 25 pin); evaluating protocol <= 5 after 0 <= protocol failed, or the comparisons in another order (the comparison-log pin); refusing floats (the 2.5 pin); keeping a negative protocol for the buffer test (the -1 with callback pin). " ++ glbDiffNote },
  { id := "pickle-save-toplevel-by-name", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler._save_toplevel_by_name"]
    statement := "For every fix_imports object, _compat_pickle table contents, file write, repr and state: from protocol 3 the names are UTF-8 (strict); below, self.fix_imports is truth-tested at the call (its error propagates) and, when true, REVERSE_NAME_MAPPING[(module, name)] renames both, else REVERSE_IMPORT_MAPPING[module] renames the module, and the names are ASCII; then GLOBAL + module + newline and name + newline in two writes, a name that does not encode (or a UnicodeEncodeError the file's write raises) becoming PicklingError(\"can't pickle module identifier {module!r} using pickle protocol {self.proto}\"), or the global-identifier one after the module line was written."
    source := "Lib/pickle.py:1229-1253", status := .proven
    prop := ``P.SaveTopSpec, thm := some ``P.saveTopSpec_proven
    notes := "Smoke-tested on 3.15.2: at protocol 2 ('builtins', 'range') writes c__builtin__\\nxrange\\n, ('builtins', 'foo') c__builtin__\\nfoo\\n, ('copyreg', 'x') ccopy_reg\\nx\\n, fix_imports=False cbuiltins\\nrange\\n; 'mé' and 'aé' at 2 and 'm\\ud800' at 3 raise the two PicklingErrors. Wrong functions that fail: the import mapping before the name mapping (the range pin); testing fix_imports at protocol 3 (the bool-log pin); one write for both lines (the aé pin keeps the module line); not catching the file's UnicodeEncodeError (the MyUEE pin); UTF-8 at protocol 2 (the mé pin). " ++ glbDiffNote },
  { id := "pickle-save-global", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_global"]
    statement := "For every attribute lookup, whichmodule, self.save, _save_toplevel_by_name, extension registry, file write and state: the name is the given one, else getattr(obj, '__qualname__', None) (only AttributeError swallowed), else obj.__name__ when that is None ('.__' in None is a TypeError); a name containing '.__' is split and each private part after the first becomes _<previous original part without leading underscores><part> (unless that is empty), then joined; module = whichmodule(obj, name); from protocol 2 a registered extension code writes EXT1/EXT2/EXT4 (code 0 RuntimeError('extension code 0 is out of range'), a negative code or one past 0x7fffffff struct.error) and returns without memoizing; else from protocol 4 save(module), save(name), STACK_GLOBAL; below 4 a dotted name is save(getattr) per further part (MARK below 2), _save_toplevel_by_name(module, first part), then save(part), TUPLE2 (TUPLE below 2) and REDUCE per part; else _save_toplevel_by_name; then memoize(obj). Every exception propagates where it is raised."
    source := "Lib/pickle.py:1164-1227", status := .proven
    prop := ``P.SaveGlobalSpec, thm := some ``P.saveGlobalSpec_proven
    notes := "Scope: names are strs; the identities of the strs that join and split create are functions of the state. Smoke-tested on 3.15.2: A._A__B.C (qualname 'A.__B.C') at 2 is c__builtin__\\ngetattr\\nq\\x00h\\x00c__main__\\nA\\nX..._A__Bq\\x01\\x86RX...Cq\\x02\\x86Rq\\x03, at 4 \\x8c\\x08__main__\\x94\\x8c\\tA._A__B.C\\x94\\x93\\x94, at 0 with MARK and TUPLE; extension codes 1, 255, 256, 65535, 65536 and 2**31-1 give EXT1/EXT2/EXT4, 0 RuntimeError, -1 and 2**31 struct.error; an object whose __qualname__ and __name__ are None raises \"argument of type 'NoneType' is not a container or iterable\". Wrong functions that fail: memoizing after an EXT opcode (the memo [] pin); hasattr-style swallowing of a raising __qualname__ (the RuntimeError pin); mangling after whichmodule (the wm-log pin); MARK or TUPLE at protocol 2 (the A.__B.C protocol 2 pin); no fallback for a None __qualname__ (the two-lookup pin); EXT at protocol 1 (the e1 protocol 1 pin); mangling with the already mangled previous part (the a.__x__.__y pin). The C twin differs on a None __qualname__ (pickle-qualname-none-twins) and on out-of-range codes (pickle-ext-code-range-twins). " ++ glbDiffNote },
  { id := "pickle-save-type", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_type"]
    statement := "For every save_reduce, save_global and state: type(None), type(NotImplemented) and type(...) are self.save_reduce(type, (singleton,), obj=obj) with that singleton; every other class is self.save_global(obj); the outcome is theirs."
    source := "Lib/pickle.py:1255-1262", status := .proven
    prop := ``P.SaveTypeSpec, thm := some ``P.saveTypeSpec_proven
    notes := "Smoke-tested on 3.15.2: pickle._dumps(type(None), 0) is c__builtin__\\ntype\\np0\\n(Ntp1\\nRp2\\n., type(...) at 2 reduces to (type, (Ellipsis,)). Wrong functions that fail: save_global for NoneType (pin); swapping the NotImplemented and Ellipsis singletons (pins); passing the type instead of the singleton (pin). " ++ glbDiffNote },
  { id := "pickle-dump-fn", pyFile := "Lib/pickle.py"
    pyFns := ["_dump"]
    statement := "For every __init__ environment (protocol, fix_imports, buffer_callback, file.write lookup), save() environment and state: _dump(obj, file, ...) is _Pickler(file, ...) (its exception propagates before anything is written), then dump(obj) on the pickler __init__ built (no frame, an empty memo, proto, bin, fast 0, fix_imports and _buffer_callback stored) with self.save the _Pickler method."
    source := "Lib/pickle.py:1892-1894", status := .proven
    prop := ``P.DumpFnSpec, thm := some ``P.dumpFnSpec_proven
    notes := "Smoke-tested on 3.15.2: pickle._dump(None, f) writes b'\\x80\\x05' then b'N.' to a logging file; at 0 b'N' then b'.'; a file without write raises TypeError with nothing written. Wrong functions that fail: writing PROTO before the protocol check (the protocol 6 pin); framing at protocol 2 (pin); keeping the caller's memo (the class pin's q\\x00 index); one write per byte at 5 (pin). " ++ glbDiffNote },
  { id := "pickle-dumps-fn", pyFile := "Lib/pickle.py"
    pyFns := ["_dumps"]
    statement := "For every __init__ and save() environment and state: _dumps(obj, ...) makes a new BytesIO, runs _Pickler(f, ...).dump(obj) into it and returns f.getvalue(), exactly the bytes the writes appended, in order; an exception propagates. Pinned against CPython's bytes for None at every protocol and a class at protocol 0; at 4 a FRAME wraps the 14 bytes that the environment's save_global (a GLOBAL line) and memoize write."
    source := "Lib/pickle.py:1896-1902", status := .proven
    prop := ``P.DumpsSpec, thm := some ``P.dumpsSpec_proven
    notes := "The plain-data mirrors with recursion bounds are pickle-dumps-twins-*. Smoke-tested on 3.15.2: pickle._dumps(None, p) for p in 0..5 and None. Wrong functions that fail: PROTO at protocol 1 (pin); no FRAME at 4 around 14 bytes (pin); returning the caller's buffer contents too (the out [7] pin); fun _ => error. " ++ glbDiffNote },
  { id := "pickle-main", pyFile := "Lib/pickle.py"
    pyFns := ["_main"]
    statement := "For every import, ArgumentParser, add_argument, parse_args, sys attribute, attribute read, open, with entry and __exit__, load and pprint (each any action receiving every argument the source passes) and state: _main imports argparse and pprint, calls ArgumentParser(description='display contents of the pickle files') and add_argument('pickle_file', nargs='+', help='the pickle file') on that parser, parse_args(args) on exactly that parser (its SystemExit propagates), reads pickle_file from the namespace (else AttributeError), then for each name in order: '-' loads from sys.stdin.buffer (sys.stdin, then its buffer; no open); any other name calls open(fn, 'rb'), enters it (no __exit__ when that raises), loads the entered value, and calls __exit__ with Nones or with the load error (its own error replacing the load error, a true answer suppressing it and leaving obj as before, unbound on the first file: UnboundLocalError); then pprint.pprint(obj). The first exception ends the loop after the earlier objects were printed."
    source := "Lib/pickle.py:1935-1951", status := .proven
    prop := ``P.MainSpec, thm := some ``P.mainSpec_proven
    notes := "Scope: parser.parse_args (Lib/argparse.py, its own rows) is an action that receives the parser spec built (constructor and add_argument calls by value) and gives the namespace or raises SystemExit; the pins' parse_args behaves as argparse does on that spec for option-free argument lists (nargs '+' needs a file, '*' takes none, no nargs exactly one). The with statement follows Python/codegen.c:5333-5400 (__exit__ then __enter__ looked up, __enter__ called; __exit__(None, None, None) after a normal body, __exit__(type, exc, tb) and its truth after a raising one). Every argument of every call is a parameter of its action and is logged by M1, so each is fixed by the pinned logs: import 'argparse'/'pprint' (mHead); ArgumentParser's description and add_argument's 'pickle_file', nargs, help, and the parser each receives (mHead logs the spec add_argument and parse_args get); parse_args' args (mHead '[a, -]' vs 'None', and the [] pin's SystemExit); the attribute 'pickle_file' (every pin; M2); the '-' comparison and sys.stdin.buffer as sys.stdin then getattr buffer on that object (the a, - pin: sys.stdin[], getattr buffer[80], load[90]); open(fn, 'rb') by its positional arguments (every 'open a rb' entry; open(fn), open(fn, 'r'), open(fn, mode='rb') all log differently); the manager entered (enter[91]); load of the entered value, not the manager (load[101]); __exit__ of the manager with no exception or with the load error (exit[91], exit UnpicklingError[92]); its truth suppressing (the s and a, s pins: UnboundLocalError, then the previous obj printed again); enter raising skips __exit__ (the e pin); pprint of obj by identity (pprint[201], pprint[190]). Wrong functions run against all 17 pins in a scratch file (each a one-token change): open(fn), open(fn, 'r'), open(fn, mode='rb'), load(sys.stdin), sys.stdout.buffer, parse_args(None), load of the manager, __exit__ without the exception, nargs='*', another description, 'pickle_files', import 'print', '--' for '-', re-raising a suppressed error: each fails at least one pin. Smoke-tested on 3.15.2: _main([fn, fn]) on a real pickle prints it twice, pickle.load on the file opened in text mode raises UnicodeDecodeError, _main(['-']) reads sys.stdin.buffer, an open whose __exit__ answers True gives UnboundLocalError(\"cannot access local variable 'obj' where it is not associated with a value\") on the first file and reprints the previous object on a later one, an __enter__ raising PermissionError propagates without __exit__, and _main([]) exits 2. " ++ glbDiffNote },
  { id := "pickle-global-name-twins", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_global"]
    statement := "save_global in Lib/pickle.py and Modules/_pickle.c choose the same name, or raise alike, for every object: refuted (a None __qualname__ falls back to __name__ in Python and is TypeError('must be str, not NoneType') in C)."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``P.GlobalNameTwins, thm := some ``P.globalNameTwins_refuted
    bug := some "pickle-qualname-none-twins"
    notes := "Reproduced on 3.15.2 and main with a metaclass whose __getattribute__ answers None for __qualname__." },
  { id := "pickle-global-name-twins-narrow", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_global"]
    statement := "When the name is given, or neither __qualname__ nor __name__ of the object answers None, the Python and C name steps of save_global agree exactly (same name, same exception)."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``P.GlobalNameTwinsNarrow, thm := some ``P.globalNameTwinsNarrow_proven },
  { id := "pickle-ext-code-twins", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_global"]
    statement := "save_global in Lib/pickle.py and Modules/_pickle.c write the same EXT opcode, or raise alike, for every registered extension code: refuted (-1 and 2**31 are RuntimeError in C, struct.error in Python)."
    source := "invariant: C accelerator vs pure-Python twin", status := .refuted
    prop := ``P.ExtCodeTwins, thm := some ``P.extCodeTwins_refuted
    bug := some "pickle-ext-code-range-twins"
    notes := "Reproduced on 3.15.2 and main by editing copyreg._extension_registry directly." },
  { id := "pickle-ext-code-twins-narrow", pyFile := "Lib/pickle.py"
    pyFns := ["_Pickler.save_global"]
    statement := "For every code from 0 to 0x7fffffff (every code copyreg.add_extension accepts, and 0) the Python and C extension steps of save_global write the same bytes or raise the same RuntimeError."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``P.ExtCodeTwinsNarrow, thm := some ``P.extCodeTwinsNarrow_proven },
  { id := "pickle-put-stores", pyFile := "Modules/_pickle.c"
    pyFns := ["load_put"]
    statement := "PUT in C, with a line and its newline unread: an empty line is truncated data; then an empty stack (above the last mark) is the underflow error, whatever the line says; then a body that int() refuses raises that error, a number past sys.maxsize in size OverflowError, a negative one ValueError; for an index from 0 to sys.maxsize the item on top of the stack is what a GET of it finds, every other index finds what it found, and the stack and the marks stay."
    source := "_pickle.c:6700-6729 (load_put), :1697-1736 (_Unpickler_MemoPut)", status := .proven
    prop := ``PutMend.Put, thm := some ``PutMend.put_proven
    notes := "Pickle/PutMend.lean. Wrong functions refuted there: always OverflowError, the item popped, the next free index used as MEMOIZE does, a negative index taken by its size. Limits: in-memory input; the number is written as str(x) writes it, up to 4300 digits; the array has no cell past its size, as in every unpickler; no allocation failure, so an index whose array would be too large is not covered." }
] ++ CW.registry ++ CW.UM.registry ++ CU.registry

end PyLean.Pickle
