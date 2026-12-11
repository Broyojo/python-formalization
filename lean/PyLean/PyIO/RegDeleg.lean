import PyLean.Registry
import PyLean.PyIO.DelegSpec

/-! Registry entries for the delegating members of `_BufferedIOMixin` and
`TextIOWrapper` (`PyIO/Deleg.lean`). -/

namespace PyLean.PyIO

open PyLean.Registry

def delegNote : String :=
  "Scope (stated in PyIO/Deleg.lean): the exact classes (BufferedReader/Writer/Random/RWPair, TextIOWrapper), so self.raw, self.buffer, self.name, self.closed, self.encoding and self.flush are the ones in _pyio.py; a class's __module__ and __qualname__ are strs. Values are an abstract type V (identity is equality); attribute lookup, calls, truth, repr, codecs.getincrementalencoder and import locale are Env fields that may run any code: each answers a new state (the wrapper's attributes may change: re-entry) and a value or any exception; `is None` is a pure test. Theorems hold for every V, world, state and Env. Difftest difftest/pyio_deleg_diff.py: the wrapped object and every value are scripted tokens whose lookups, calls, truth and repr log themselves, may patch the wrapper and answer or raise; _pyio.codecs and import locale are scripted too; it compares answer/exception, the request log (arguments by identity) and the wrapper's attributes."

def delegEntries : List Entry := [
  { id := "pyio-mixin-delegation", pyFile := "Lib/_pyio.py"
    pyFns := ["_BufferedIOMixin.__init__", "_BufferedIOMixin.closed", "_BufferedIOMixin.name",
      "_BufferedIOMixin.mode", "_BufferedIOMixin.fileno", "_BufferedIOMixin.isatty"]
    statement := "_BufferedIOMixin.__init__(raw) stores raw as _raw and changes nothing else; then, and for every state (whatever _raw is after re-entry, None included), the closed, name and mode properties answer _raw's attribute of that name (the object itself, not bool() of it; its exception unchanged; the state its code left), and fileno()/isatty() look the method up on _raw and call it with no argument, answering its result or propagating the lookup's or the call's exception."
    source := "the bodies _pyio.py:774-775, :839-848, :869-873; the class docstring :767-771 ('This passes most requests on to the underlying raw stream')"
    status := .proven, prop := ``Dlg.MixDelegSpec, thm := some ``Dlg.mixDelegSpec_proven
    notes := "Wrong functions that fail: an __init__ that keeps the old _raw (the first conjunct at any raw differing from it); closed answering False on a detached (None) raw instead of the AttributeError (getattr of None is Env's, so the statement fixes it as the lookup); fileno() calling the method with an argument, or answering the method object without calling it; name reading 'mode'. Smoke-tested on 3.15.2 through the difftest. " ++ delegNote },
  { id := "pyio-mixin-getstate", pyFile := "Lib/_pyio.py"
    pyFns := ["_BufferedIOMixin.__getstate__"]
    statement := "_BufferedIOMixin.__getstate__() raises TypeError('cannot pickle ' + repr(type(self).__name__) + ' object') for every class name, through str.__repr__ (UnicodeObj.unicodeRepr): a printable-ASCII name without quote or backslash in single quotes, a'b as \"a'b\"."
    source := "the body _pyio.py:850-851"
    status := .proven, prop := ``Dlg.MixGetstateSpec, thm := some ``Dlg.mixGetstateSpec_proven
    notes := "Wrong functions that fail: f\"'{name}'\" (the a'b conjunct); a fixed 'BufferedReader' (any other name); always double quotes (the ASCII conjunct). The difftest runs it on subclasses named BufferedReader, a'b, a\"b, a\\b, é and x\\ny. " ++ delegNote },
  { id := "pyio-mixin-repr", pyFile := "Lib/_pyio.py"
    pyFns := ["_BufferedIOMixin.__repr__"]
    statement := "_BufferedIOMixin.__repr__(), for every state and object behaviour: self.name (the raw's name); an AttributeError (any subclass, any message, also from a None raw) gives '<module.qualname>', another exception propagates; otherwise repr(name), whose exception propagates, gives '<module.qualname name=REPR>'."
    source := "the body _pyio.py:853-861"
    status := .proven, prop := ``Dlg.MixReprSpec, thm := some ``Dlg.mixReprSpec_proven
    notes := "Wrong functions that fail: catching every exception from self.name; catching the AttributeError of repr(name) too (it is outside the try); str(name) instead of repr; omitting the module. " ++ delegNote },
  { id := "pyio-dealloc-warn-delegation", pyFile := "Lib/_pyio.py"
    pyFns := ["_BufferedIOMixin._dealloc_warn", "TextIOWrapper._dealloc_warn"]
    statement := "_dealloc_warn(source) of _BufferedIOMixin and TextIOWrapper (the same body over _raw / _buffer), for every state and object behaviour: getattr(inner, '_dealloc_warn', None), where an AttributeError (any subclass) does nothing and another exception propagates; the value found is tested for truth (its exception propagates, false does nothing), and a true one is called with the very source object as its only argument, its exception propagating and its answer dropped; the result is None."
    source := "the bodies _pyio.py:863-865 and :2735-2737"
    status := .proven, prop := ``Dlg.DeallocWarnSpec, thm := some ``Dlg.deallocWarnSpec_proven
    notes := "Wrong functions that fail: calling it without testing truth (a false value is never called); swallowing the call's exception; passing self or repr(source) instead of source; letting a non-AttributeError from the lookup be swallowed. " ++ delegNote },
  { id := "pyio-textio-delegation", pyFile := "Lib/_pyio.py"
    pyFns := ["TextIOWrapper.closed", "TextIOWrapper.name"]
    statement := "TextIOWrapper.closed and .name, for every state: the buffer's attribute of that name (the object itself, its exception unchanged, the state its code left)."
    source := "the bodies _pyio.py:2266-2272"
    status := .proven, prop := ``Dlg.TWDelegSpec, thm := some ``Dlg.tWDelegSpec_proven
    notes := "Wrong functions that fail: bool(buffer.closed); False for a detached buffer; name reading 'mode'. " ++ delegNote },
  { id := "pyio-textio-close", pyFile := "Lib/_pyio.py"
    pyFns := ["TextIOWrapper.close"]
    statement := "TextIOWrapper.close(), for every state and object behaviour: nothing when _buffer is None; otherwise buffer.closed and its truth (either exception propagates; true does nothing); then self.flush() (buffer.flush() looked up and called, then _telling = _seekable as they are after it) and, whether or not the flush raised, close() looked up on _buffer as it stands after the flush and called with no argument: its exception wins, else the flush's exception propagates, else None."
    source := "the body _pyio.py:2259-2264 with flush :2255-2257"
    status := .proven, prop := ``Dlg.TWCloseSpec, thm := some ``Dlg.tWCloseSpec_proven
    notes := "Wrong functions that fail: skipping buffer.close() when flush raised (try/finally); letting the flush's exception win over close's; reusing the buffer read before flush (a flush that re-enters and swaps _buffer shows it); closing an already-closed buffer; setting _telling when flush raised. " ++ delegNote },
  { id := "pyio-textio-detach", pyFile := "Lib/_pyio.py"
    pyFns := ["TextIOWrapper.detach"]
    statement := "TextIOWrapper.detach(), for every state and object behaviour: ValueError('buffer is already detached') with nothing called when _buffer is None; otherwise self.flush() (its exception propagates, _buffer kept); then _buffer becomes None and the buffer object it held after the flush is answered."
    source := "the body _pyio.py:2514-2520 with flush :2255-2257"
    status := .proven, prop := ``Dlg.TWDetachSpec, thm := some ``Dlg.tWDetachSpec_proven
    notes := "Wrong functions that fail: detaching before the flush (a raising flush must keep _buffer); answering the buffer read before the flush; not clearing _buffer; a different message. " ++ delegNote },
  { id := "pyio-textio-repr", pyFile := "Lib/_pyio.py"
    pyFns := ["TextIOWrapper.__repr__"]
    statement := "TextIOWrapper.__repr__(), for every state and object behaviour: '<module.qualname', then ' name=' + repr(self.name) unless reading the buffer's name raises AttributeError (another exception, or repr's, propagates), then ' mode=' + repr(mode) unless the instance attribute mode is absent (read after the name step), then ' encoding=' + repr(_encoding) + '>'."
    source := "the body _pyio.py:2164-2179"
    status := .proven, prop := ``Dlg.TWReprSpec, thm := some ``Dlg.tWReprSpec_proven
    notes := "Wrong functions that fail: reading mode before name (a re-entrant name lookup that sets or deletes mode shows it); catching repr's exceptions; str() instead of repr; omitting encoding when name is missing. " ++ delegNote },
  { id := "pyio-textio-get-encoder", pyFile := "Lib/_pyio.py"
    pyFns := ["TextIOWrapper._get_encoder"]
    statement := "TextIOWrapper._get_encoder(), for every state and object behaviour: codecs.getincrementalencoder(_encoding), its exception propagating with nothing stored; then the factory called with _errors (as it is after the lookup) as its only argument, its exception propagating with nothing stored; the encoder is stored as _encoder and answered (the same object)."
    source := "the body _pyio.py:2304-2307"
    status := .proven, prop := ``Dlg.GetEncoderSpec, thm := some ``Dlg.getEncoderSpec_proven
    notes := "Wrong functions that fail: not storing _encoder; storing the factory; calling the factory with no argument or with _encoding; answering a new encoder rather than the stored one. " ++ delegNote },
  { id := "pyio-textio-locale-encoding", pyFile := "Lib/_pyio.py"
    pyFns := ["TextIOWrapper._get_locale_encoding"]
    statement := "TextIOWrapper._get_locale_encoding(), for every state and object behaviour: import locale; an ImportError (any subclass, ModuleNotFoundError included) answers the str 'utf-8', another exception propagates; otherwise locale.getencoding() (looked up on the module and called with no argument), whose answer or exception is the result."
    source := "the body _pyio.py:2335-2342"
    status := .proven, prop := ``Dlg.LocaleEncodingSpec, thm := some ``Dlg.localeEncodingSpec_proven
    notes := "Wrong functions that fail: catching the exception of getencoding() too; catching every exception from the import; 'utf8' or 'UTF-8'; locale.getpreferredencoding(). The difftest replaces builtins.__import__ for 'locale' with a scripted importer. " ++ delegNote },
  { id := "pyio-stringio-repr", pyFile := "Lib/_pyio.py"
    pyFns := ["StringIO.__repr__"]
    statement := "StringIO.__repr__() is object.__repr__ (Objects/typeobject.c:7538-7563), for every class and address: '<module.qualname object at 0x...>' (lowercase hex) when the class's __module__ is a str other than 'builtins', otherwise '<name object at 0x...>' with the class's __name__ (an absent __module__ is cleared, a non-str one dropped); a plain _pyio.StringIO gives '<_pyio.StringIO object at 0x...>', naming no buffer, mode or encoding."
    source := "the body _pyio.py:2773-2776 and object_repr, Objects/typeobject.c:7538-7563, type_module :1643-1667, %p of PyUnicode_FromFormat"
    status := .proven, prop := ``Dlg.SIOReprSpec, thm := some ``Dlg.sIOReprSpec_proven
    notes := "Scope: the class is a heap type (any StringIO subclass); %p is glibc's 0x plus lowercase hex as on the pod. Wrong functions that fail: TextIOWrapper.__repr__ (it adds encoding=None); the qualname in the fallback (tp_name is __name__); uppercase hex; treating a non-str __module__ as a str. Smoke-tested on 3.15.2: the difftest (difftest/pyio_deleg_diff.py, cls sio) builds subclasses with __module__ non-str, 'builtins', '_pyio', '' and others, sets __qualname__ (an absent __module__ is not reachable for a StringIO subclass: ABCMeta.__new__ runs in abc.py, whose __name__ type() takes; the model gives it the non-str branch, as object_repr does), and compares repr() with the address replaced by the model's 0x0 (so 0x + lowercase hex of id() is checked too)." }
]

end PyLean.PyIO
