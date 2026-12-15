import PyLean.Registry
import PyLean.UnicodeObj.CodecsPyMaps
import PyLean.UnicodeObj.CodecsPyStreamBody
import PyLean.UnicodeObj.CodecsPyReadWit

/-! Registry entries for the codec base classes and helpers of `Lib/codecs.py`
(`CodecInfo`, the incremental coders, `iterencode`/`iterdecode`, the charmap helpers). -/

namespace PyLean.UnicodeObj

open PyLean.Registry PyLean.UnicodeObj.CodecsPy

def codecsPyEntries : List Entry := [
  { id := "unicodeobj-codecs-py-codecinfo-new", pyFile := "Lib/codecs.py"
    pyFns := ["CodecInfo.__new__"]
    statement := "For every cls (any object; a type given by its tp_name, tuple-subtype test, tp_base chain with each tp_new, whether it is tuple, whether its instances have a __dict__), every way stores into its instances behave (a class __setattr__, or per name what the MRO holds: nothing, a data descriptor with a fallible effectful __set__, another attribute), arguments and state: CodecInfo.__new__ raises tuple.__new__'s TypeErrors in tp_new_wrapper's order with nothing changed (not a type object, not a subtype of tuple, then on the staticbase 'cannot create' for a NULL tp_new and 'is not safe, use S.__new__()' for another tp_new than tuple_new); otherwise it makes the stores name, encode, decode, incrementalencoder, incrementaldecoder, streamwriter, streamreader and then _is_text_encoding only when that argument is not None, in this order, stopping at the first failing one, and returns the tuple (encode, decode, streamreader, streamwriter); each store calls the class __setattr__, else a data descriptor's __set__, else sets the instance __dict__, else raises AttributeError \"'T' object attribute 'n' is read-only\" when the MRO has a non-data attribute n and \"'T' object has no attribute 'n' and no __dict__ for setting new attributes\" when it has none (T cut to 100 UTF-8 bytes); on a fresh instance with a __dict__ and no __setattr__ or data descriptor the __dict__ is exactly those stores, the object satisfies the reviewed ItemsMatchAttrs and the registry's text check takes the truth of _is_text_encoding or the class default True."
    source := "codecs.rst, CodecInfo; invariant: the attributes the C API reads"
    status := .proven, prop := ``CodecInfoNewSpec, thm := some ``codecInfoNewSpec_proven
    notes := "Argument binding (missing or extra arguments) is the call machinery's. The type facts and store behaviour are inputs: PyType_IsSubtype reads tp_mro, the walk reads tp_base and tp_new, _PyType_Lookup the MRO dicts (no Python code runs there; a str-subclass key in a class dict is out of scope). Witnesses (time.struct_time, type(sys.version_info), 5, the review's read-only class, a no-__dict__ class, a data descriptor then no __dict__, a 150-character class name) checked on 3.15.2." },
  { id := "unicodeobj-codecs-py-codecinfo-repr", pyFile := "Lib/codecs.py"
    pyFns := ["CodecInfo.__repr__"]
    statement := "For every instance, world and id: a missing name raises AttributeError before any conversion; with str __module__ and __qualname__ the repr is '<module.qualname object for encoding NAME at 0xHEX>' with NAME the str of a str, None or int name and HEX the lower-case hex of id(self); any other name's __str__ is spliced in or its exception propagates, after __module__'s."
    source := "codecs.py:110"
    status := .proven, prop := ``CodecInfoReprSpec, thm := some ``codecInfoReprSpec_proven
    notes := "id(self) is a parameter (object identity)." },
  { id := "unicodeobj-codecs-py-codecinfo-getnewargs", pyFile := "Lib/codecs.py"
    pyFns := ["CodecInfo.__getnewargs__"]
    statement := "tuple(self): an exact tuple comes back as the same object; a tuple subclass without its own __iter__ gives a new exact tuple of its items; a subclass with __iter__ or any user object gives what its iterator yields, or the exception; None and int raise 'object is not iterable'; for a CodecInfo built by __new__ the result is (encode, decode, streamreader, streamwriter) and __new__ rebuilds the same items from it."
    source := "invariant: copy/pickle round trip (codecs.py:114-115)"
    status := .proven, prop := ``CodecInfoGetnewargsSpec, thm := some ``codecInfoGetnewargsSpec_proven },
  { id := "unicodeobj-codecs-py-encoder-state", pyFile := "Lib/codecs.py"
    pyFns := ["IncrementalEncoder.__init__", "BufferedIncrementalEncoder.__init__", "BufferedIncrementalEncoder.reset",
      "BufferedIncrementalEncoder.getstate", "BufferedIncrementalEncoder.setstate"]
    statement := "IncrementalEncoder.__init__ stores errors then buffer = '' (exactly {'errors': errors, 'buffer': ''} on a fresh instance) and the buffered __init__ leaves the same; reset stores buffer = ''; getstate is self.buffer or 0 (AttributeError for a missing buffer, a user object's __bool__ decides and may raise); setstate stores state or ''; after __init__ or reset getstate() is 0, and setstate(getstate()) restores every str buffer."
    source := "IncrementalEncoder docstrings (codecs.py:183-221); codecs.rst, IncrementalEncoder.getstate/setstate"
    status := .proven, prop := ``IncEncStateSpec, thm := some ``incEncStateSpec_proven },
  { id := "unicodeobj-codecs-py-decoder-state", pyFile := "Lib/codecs.py"
    pyFns := ["IncrementalDecoder.__init__", "BufferedIncrementalDecoder.__init__", "BufferedIncrementalDecoder.reset",
      "BufferedIncrementalDecoder.getstate", "BufferedIncrementalDecoder.setstate"]
    statement := "IncrementalDecoder.__init__ stores only errors; the buffered __init__ stores errors then buffer = b'' (exactly {'errors': errors, 'buffer': b''}); reset stores b''; getstate returns the new tuple (buffer, 0) or raises AttributeError for a missing buffer; setstate stores state[0] (first item, character or byte; IndexError/TypeError with nothing stored for an empty or unsubscriptable state; a user __getitem__'s answer); after __init__ and reset getstate() is (b'', 0), setstate((b'', 0)) equals reset(), and setstate(getstate()) restores every buffer."
    source := "IncrementalDecoder.getstate/setstate docstrings, codecs.py:284-304"
    status := .proven, prop := ``IncDecStateSpec, thm := some ``incDecStateSpec_proven },
  { id := "unicodeobj-codecs-py-buffered-code", pyFile := "Lib/codecs.py"
    pyFns := ["BufferedIncrementalEncoder.encode", "BufferedIncrementalDecoder.decode"]
    statement := "For every instance, world, fallible _buffer_encode/_buffer_decode, input and final: the body reads buffer, computes buffer + input, reads errors, calls the callback with (data, errors, final), unpacks (result, consumed) and stores buffer = data[consumed:], stopping at the first failure with every earlier effect kept and the callback's own stores overwritten only on success; for str (bytes) buffer and input and a callback answering (result, n) the buffer becomes (buffer + input)[n:] and result is returned, (result, None) keeps all; +, [start:] and two-target unpacking on builtin values give CPython's results and messages."
    source := "codecs.py:239-245, 322-328 comments ('keep unencoded input until the next call'); invariant"
    status := .proven, prop := ``BufferedCodeSpec, thm := some ``bufferedCodeSpec_proven },
  { id := "unicodeobj-codecs-py-iterencode", pyFile := "Lib/codecs.py"
    pyFns := ["iterencode", "iterdecode"]
    statement := "Calling iterencode/iterdecode runs nothing; the first next looks the codec up (LookupError for an unknown encoding or a None attribute), calls the factory with (errors, **kwargs) and iter(iterator), raising there and then finishing; afterwards the yielded values and the ending are exactly those of the plain loop that emits each true coder output and then the true output of coder.meth(''/b'', True), an exception arriving at the next that reaches it after the earlier outputs; for a tuple of inputs and hook-free outputs, the true values of [f(x) for x in inputs] + [final]."
    source := "iterencode/iterdecode docstrings; codecs.rst"
    status := .proven, prop := ``IterCodecSpec, thm := some ``iterCodecSpec_proven
    notes := "A re-entrant next() on the generator from inside the iterator or coder (genobject.c's 'generator already executing') is not modelled. The registry lookup is the reviewed libGetIncremental." },
  { id := "unicodeobj-codecs-py-identity-dict", pyFile := "Lib/codecs.py"
    pyFns := ["make_identity_dict"]
    statement := "For every world and every fallible, effectful __hash__ and == (no law assumed): iter(rng) runs first and its exception is the result; each step calls next (its exception is the result, StopIteration returns the dict so far) and stores d[x] = x: the hash (an exact TypeError becomes 'cannot use T as a dict key (msg)'), then on a non-empty dict the reviewed DcHashTab lookup in CPython's probe order with each stored == x Python code whose exception stops the store, then the found entry's value replaced with its key object kept, or (x, x) appended; the state threads through every step."
    source := "make_identity_dict docstring; invariant: no failure path swallowed"
    status := .proven, prop := ``IdentityDictSpec, thm := some ``identityDictSpec_proven
    notes := "Dict tables are CoreLibs.EnumDC.DcHashTab (reviewed); its scope applies: the comprehension's dict is unreachable from __eq__/__hash__, so the post-compare re-checks always pass. Witnesses (non-transitive ==, raising ==) checked on 3.15.2." },
  { id := "unicodeobj-codecs-py-encoding-map", pyFile := "Lib/codecs.py"
    pyFns := ["make_encoding_map"]
    statement := "For every world and every fallible, effectful __hash__ and == (no law assumed): decoding_map.items() then iter() run first, each exception the result; each step calls next, unpacks k, v (its exception the result), runs v in m (hash, then the DcHashTab lookup with fallible ==; False on the empty dict without a compare) and then a separate store m[v] = k when absent or m[v] = None when present (hash and lookup again, value replaced keeping the key, or pair appended), every exception stopping the loop with the state it left."
    source := "make_encoding_map docstring: 'If a target mapping in the decoding map occurs multiple times, then that target is mapped to None'; codecs.py:1105-1109"
    status := .proven, prop := ``EncodingMapSpec, thm := some ``encodingMapSpec_proven
    notes := "Dict tables are CoreLibs.EnumDC.DcHashTab (reviewed). m is a local; changing it from inside __eq__ through frame introspection is out of scope (DcHashTab omits the post-compare re-checks). Witnesses (two lookups: {K1: 2}; store-time == raising) checked on 3.15.2." },
  { id := "unicodeobj-codecs-py-stream-getattr", pyFile := "Lib/codecs.py"
    pyFns := ["StreamWriter.__getattr__", "StreamReader.__getattr__", "StreamReaderWriter.__getattr__",
      "StreamRecoder.__getattr__"]
    statement := "For every class, world and instance state, __getattr__(name) of the four wrappers reads self.stream (instance __dict__, then class) and returns getattr(stream, name): the stream's value or exception for a str name, TypeError 'attribute name must be string, not T' otherwise; with no stream anywhere it raises RecursionError 'maximum recursion depth exceeded' (__getattr__ calling itself); attribute reads on self take the __dict__, then the class (functions bound), then __getattr__, and self.n(args) calls what they find with exactly args."
    source := "docstring 'Inherit all other methods from the underlying stream' (codecs.py:407-412, 659-664, 747-752, 868-873)"
    status := .proven, prop := ``StreamAttrSpec, thm := some ``streamAttrSpec_proven
    notes := "Classes overriding __getattribute__/__getattr__ or with data descriptors are out of scope (CodecsPyStream). getattr on the stream is a fallible hook. RecursionError message measured on 3.15.2." },
  { id := "unicodeobj-codecs-py-stream-writer", pyFile := "Lib/codecs.py"
    pyFns := ["StreamWriter.__init__", "StreamWriter.write", "StreamWriter.writelines", "StreamWriter.seek"]
    statement := "For every class, world, argument and state: __init__ stores stream then errors; write looks up self.encode, reads self.errors, calls encode(object, errors), unpacks two values and calls self.stream.write with the first only, returning None; writelines looks up self.write, computes ''.join(list) (iter TypeErrors become 'can only join an iterable', items must be str: 'sequence item i: expected str instance, T found') and calls write once; seek calls self.stream.seek(offset, whence) and then self.reset() only when whence == 0 and then offset == 0; the first exception stops each body with the state it left."
    source := "StreamWriter docstrings (codecs.py:351-405)"
    status := .proven, prop := ``StreamWriterAll, thm := some ``streamWriterAll_proven
    notes := "Stated over the attribute, join, splitlines and == 0 primitives of StreamAttrSpec/StreamOpsSpec (same entry). b''.join's __buffer__ of a user object is a hook." },
  { id := "unicodeobj-codecs-py-stream-exit-reduce", pyFile := "Lib/codecs.py"
    pyFns := ["StreamWriter.__exit__", "StreamReader.__exit__", "StreamReaderWriter.__exit__", "StreamRecoder.__exit__",
      "StreamWriter.__reduce_ex__", "StreamReader.__reduce_ex__", "StreamReaderWriter.__reduce_ex__",
      "StreamRecoder.__reduce_ex__"]
    statement := "__exit__ reads self.stream, calls close() and returns None whatever close answers (a true answer does not suppress the with block's exception), the first exception propagating; __reduce_ex__ raises TypeError \"can't serialize C\" with C the class __name__, changing nothing."
    source := "codecs.py:417-421 (and the three copies); invariant: with-statement semantics"
    status := .proven, prop := ``StreamExitAll, thm := some ``streamExitAll_proven },
  { id := "unicodeobj-codecs-py-stream-reader-misc", pyFile := "Lib/codecs.py"
    pyFns := ["StreamReader.__init__", "StreamReader.reset", "StreamReader.seek", "StreamReader.__next__",
      "StreamReader.readlines"]
    statement := "StreamReader.__init__ stores stream, errors, bytebuffer=b'', then _empty_charbuffer = self.charbuffertype() (str() is ''), charbuffer = self._empty_charbuffer read back, linebuffer = None (exactly that __dict__ on a fresh base instance); reset stores bytebuffer=b'', charbuffer=self._empty_charbuffer, linebuffer=None; seek calls self.stream.seek(offset, whence) then self.reset() always; __next__ returns self.readline() when true and raises StopIteration otherwise; readlines returns self.read().splitlines(keepends) (str/bytes/bytearray splitlines with keepends' truth, sizehint unused); every hook fallible, first exception stops."
    source := "StreamReader docstrings (codecs.py:429-654)"
    status := .proven, prop := ``StreamReaderAll, thm := some ``streamReaderAll_proven },
  { id := "unicodeobj-codecs-py-stream-reader-read", pyFile := "Lib/codecs.py"
    pyFns := ["StreamReader.read"]
    statement := "For every world, self.decode (its attribute load fallible and able to run code and change state, then the loaded callable fallible with any answer), argument (size, chars, firstline of any type) and reader state (stream, errors, bytebuffer, _empty_charbuffer, charbuffer of any value; linebuffer None or a list): read first merges a non-empty linebuffer into charbuffer (_empty_charbuffer.join loaded, then self.linebuffer read again as its argument, then the call; for a str separator every item passing PyUnicode_Check, a str or an instance of a str subclass, contributes its characters with no method call, the first other item raising 'sequence item i: expected str instance, T found') and sets linebuffer None; evaluates chars < 0 once and takes chars = size when true; then loops, by base case and every step: chars >= 0 and len(charbuffer) >= chars stop it; stream.read() for size < 0 else stream.read(size); data = bytebuffer + newdata; a false data stops; self.decode(data, self.errors) in Python's order (the callee self.decode loaded first, then self.errors read in the state the load left, then the loaded callable called) and unpacked into two, where an exception that is not a UnicodeDecodeError (subclasses included) propagates, a UnicodeDecodeError propagates unless firstline is true, and then self.decode is loaded (before its arguments, so code below that rebinds it does not change what runs), exc.start is read (the int of UnicodeDecodeError's Py_ssize_t member, or, for a subclass that shadows it with a class attribute, property or __getattribute__, that code run fallibly on the state with any answer), data[:start] is taken with that answer as stop (None: all of data; int: clamped prefix; an __index__ object: its hook's answer or exception; str/bytes/bytearray/tuple: TypeError 'slice indices must be integers or have an __index__ method'), self.errors is read after it and the callable loaded first runs on (data[:start], errors) and the error is re-raised when its text has at most one line (splitlines(keepends=True)), else the shorter decode is used; bytebuffer = data[decodedbytes:]; charbuffer += newchars; a false newdata stops; finally chars < 0 (again) returns the whole charbuffer and stores _empty_charbuffer, else returns charbuffer[:chars] and keeps charbuffer[chars:]. Every comparison, len, +, +=, slice, join and splitlines is CPython's for builtin values (messages included) or the user object's hook; the first exception stops with the state it left. With chars = n >= 0 the result from a str buffer c is c[:n] and c[n:] stays: never more than n characters, nothing lost or duplicated."
    source := "StreamReader.read docstring (codecs.py:459-483): chars bound; invariant: exact body"
    status := .proven, prop := ``StreamReaderReadAll, thm := some ``streamReaderReadAll_proven
    notes := "Reader state is a record of the six attributes __init__ creates (a subclass that skips __init__ or adds properties/__getattr__/__setattr__ for them, or shares the linebuffer list, is out of scope); exceptions are (class, message) with a classifier for isinstance(e, UnicodeDecodeError) and a resolver for exc.start: the member (Objects/exceptions.c:3701-3702, :3924) or a subclass override run as fallible, state-changing code answering any object; str/bytes subclass instances are user objects whose operators, len, slicing and methods are hooks, with their type tests (PyUnicode_Check in ''.join, isinstance at :569-570) and str characters given by RX.strSub/bytesSub; isinstance runs no user code (no __class__ override); comparisons with an exact tuple go to the hook. Witness wit_read_join_sub (linebuffer [MyStr('ab'), 'c'] with MyStr's __str__/__add__/__radd__ raising joins to 'abc'; ['a', MyStr('b'), 3] raises 'sequence item 2: expected str instance, int found') checked on 3.15.2, which rejects an exact-type item check. Difftest codecspy_read (str-subclass instances in linebuffer, charbuffer and decoder results, readline(size=-1) reaching their endswith, utf-8/utf-16-le/latin-1/identity/scripted decoders, chunked streams with split multibyte and split \\r\\n, str/None/int chunks, scripted UnicodeDecodeError and subclass with every start, and UDE_* subclasses whose start is None, 'x', b'x', 1.5, an int, an __index__ object (answering or raising), or a property that raises or sets self.errors) agrees with 3.15.2. Witnesses wit_start_member/none/str/index/index_raises/raises/mutates checked on 3.15.2; codecs.py mutants (start read from the member descriptor, a raising getter swallowed, None start as 0, self.errors read before exc.start) rejected there. Witnesses wit_decode_loaded_first (an __index__ hook on start rebinds self.decode in the instance __dict__: the recovery still runs the old method, the next iteration the new one) and wit_decode_load_before_errors (decode a property that sets self.errors: the call gets the new errors) checked on 3.15.2, which rejects self.decode resolved after the arguments and self.errors read before the load. Witnesses wit_read_chars, wit_read_size, wit_read_firstline_ok checked on 3.15.2; mutants ([:chars+1], no chars=size, len(lines)<=2, bytebuffer dropped) rejected there." },
  { id := "unicodeobj-codecs-py-stream-reader-readline", pyFile := "Lib/codecs.py"
    pyFns := ["StreamReader.readline"]
    statement := "For every world, self.read override (any callable; the base read is the modelled one), argument (size, keepends of any type) and reader state: a non-empty linebuffer gives its first item (cut by splitlines(keepends=False)[0] when keepends is false), removes it and, when one item is left, moves it into charbuffer with linebuffer None; otherwise readsize = size or 72, line = _empty_charbuffer, and the loop, by base case and every step: data = self.read(readsize, firstline=True); a true data that is a str/bytes ending in \\r, or an instance of a str (bytes) subclass whose data.endswith('\\r') (b'\\r') method call answers a true object (its exception propagates), gets += self.read(size=1, chars=1); line += data; lines = line.splitlines(keepends=True); two or more lines return the first (cut when keepends is false) and cache the rest: with three or more the last gets += charbuffer, linebuffer = the list and charbuffer = None, with two the second + charbuffer becomes charbuffer; one line that != its cut form stores ''.join([]) + charbuffer and returns it with or without its end by keepends' truth; else a false data or a size that is not None returns line (cut when line is true and keepends false); else readsize *= 2 while readsize < 8000 and the loop goes on. First exception stops with the state it left."
    source := "StreamReader.readline docstring (codecs.py:539-545); invariant: exact body"
    status := .proven, prop := ``StreamReaderReadlineAll, thm := some ``streamReaderReadlineAll_proven
    notes := "Scope as for unicodeobj-codecs-py-stream-reader-read; a user object's splitlines answers a list. Witness wit_readline_endswith_sub (self.read answering a str-subclass instance: its endswith('\\r') is called once, a 0 answer stops, a 1 answer reads one more character) checked on 3.15.2. Witnesses wit_readline_cr ('a\\r' + '\\nb' at size 2 gives 'a\\r\\n' via read(size=1, chars=1)), wit_readline_cache, wit_readline_noends checked on 3.15.2; mutants (no extra read at \\r, no del linebuffer[0], size or 64, keepends test flipped) rejected there." },
  { id := "unicodeobj-codecs-read-firstline-reraise", pyFile := "Lib/codecs.py"
    pyFns := ["StreamReader.read"]
    statement := "read(size, firstline=True) with a UnicodeDecodeError after the first line terminator returns the lines before it (docstring); refuted: over b'a\\nb\\nc\\xff' with a strict decoder, read(72, firstline=True) recovers 'a\\nb\\nc', loops on because 5 < 72, decodes the kept b'\\xff' again, fails at 0 and re-raises; readline() raises the same way on every call."
    source := "StreamReader.read docstring, codecs.py:473-476"
    status := .refuted, prop := ``ReadFirstlinePromise, thm := some ``readFirstlinePromise_refuted
    bug := some "unicodeobj-codecs-read-firstline-reraise"
    notes := "Counterexample run by decide +kernel on the ASCII reader of CodecsPyReadWit; reproduced with codecs.getreader('utf-8') on 3.15.2 and main." },
  { id := "unicodeobj-codecs-py-stream-rw", pyFile := "Lib/codecs.py"
    pyFns := ["StreamReaderWriter.__init__", "StreamReaderWriter.__next__", "StreamReaderWriter.reset",
      "StreamReaderWriter.seek"]
    statement := "StreamReaderWriter.__init__ stores stream, reader = Reader(stream, errors), writer = Writer(stream, errors), errors in that order; __next__ is next(self.reader) ('T object is not an iterator' for builtins, StopIteration at the end); reset calls reader.reset() then writer.reset(); seek calls stream.seek(offset, whence), reader.reset(), and writer.reset() only when whence == 0 and then offset == 0; first exception stops."
    source := "StreamReaderWriter docstrings (codecs.py:690-745)"
    status := .proven, prop := ``StreamRWAll, thm := some ``streamRWAll_proven
    notes := "A StopIteration carrying a value is not distinguished from a bare one." },
  { id := "unicodeobj-codecs-py-stream-recoder", pyFile := "Lib/codecs.py"
    pyFns := ["StreamRecoder.__init__", "StreamRecoder.read", "StreamRecoder.readline", "StreamRecoder.readlines",
      "StreamRecoder.__next__", "StreamRecoder.write", "StreamRecoder.writelines", "StreamRecoder.seek"]
    statement := "StreamRecoder.__init__ stores stream, encode, decode, reader = Reader(stream, errors), writer = Writer(stream, errors), errors; read(size), readline (no argument when size is None, else size), readlines (reader.read() then splitlines(keepends=True) by keyword) and __next__ pass the reader's data through self.encode(data, self.errors) and keep the first of two unpacked values; write and writelines (b''.join first: bytes/bytearray items, 'sequence item i: expected a bytes-like object, T found') pass through self.decode and return self.writer.write(...); seek calls reader.seek then writer.seek with (offset, whence); first exception stops."
    source := "StreamRecoder docstrings (codecs.py:787-866)"
    status := .proven, prop := ``StreamRecoderAll, thm := some ``streamRecoderAll_proven },
  { id := "unicodeobj-codecs-py-srw-read", pyFile := "Lib/codecs.py"
    pyFns := ["StreamReaderWriter.read"]
    statement := "For every class, world, size and state, StreamReaderWriter.read(size) reads self.reader (instance __dict__, class, then __getattr__ as in StreamAttrSpec), its exception the result, and returns exactly what self.reader.read(size) answers (value or exception, with the state it left), size the only, positional, argument."
    source := "codecs.py:708-710; __init__ docstring (:692-702): Reader, Writer provide the StreamReader, StreamWriter interface"
    status := .proven, prop := ``SrwReadSpec, thm := some ``srwReadSpec_proven },
  { id := "unicodeobj-codecs-py-srw-readline", pyFile := "Lib/codecs.py"
    pyFns := ["StreamReaderWriter.readline"]
    statement := "For every class, world, size, keepends and state, StreamReaderWriter.readline(size, keepends) reads self.reader, its exception the result, and returns exactly what self.reader.readline(size, keepends) answers, the two passed positionally in that order (keepends not dropped)."
    source := "codecs.py:712-714"
    status := .proven, prop := ``SrwReadlineSpec, thm := some ``srwReadlineSpec_proven },
  { id := "unicodeobj-codecs-py-srw-readlines", pyFile := "Lib/codecs.py"
    pyFns := ["StreamReaderWriter.readlines"]
    statement := "For every class, world, sizehint, keepends and state, StreamReaderWriter.readlines(sizehint, keepends) reads self.reader, its exception the result, and returns exactly what self.reader.readlines(sizehint, keepends) answers, the two passed positionally in that order."
    source := "codecs.py:716-718"
    status := .proven, prop := ``SrwReadlinesSpec, thm := some ``srwReadlinesSpec_proven },
  { id := "unicodeobj-codecs-py-srw-write", pyFile := "Lib/codecs.py"
    pyFns := ["StreamReaderWriter.write"]
    statement := "For every class, world, data and state, StreamReaderWriter.write(data) reads self.writer, its exception the result, and returns exactly what self.writer.write(data) answers (not None, not the reader's)."
    source := "codecs.py:728-730; __init__ docstring (:692-702): Reader, Writer provide the StreamReader, StreamWriter interface"
    status := .proven, prop := ``SrwWriteSpec, thm := some ``srwWriteSpec_proven },
  { id := "unicodeobj-codecs-py-srw-writelines", pyFile := "Lib/codecs.py"
    pyFns := ["StreamReaderWriter.writelines"]
    statement := "For every class, world, list and state, StreamReaderWriter.writelines(list) reads self.writer, its exception the result, and returns exactly what self.writer.writelines(list) answers (no join, no write)."
    source := "codecs.py:732-734"
    status := .proven, prop := ``SrwWritelinesSpec, thm := some ``srwWritelinesSpec_proven },
  { id := "unicodeobj-codecs-py-recoder-reset", pyFile := "Lib/codecs.py"
    pyFns := ["StreamRecoder.reset"]
    statement := "For every class, world and state, StreamRecoder.reset() reads self.reader and calls its reset(), then reads self.writer and calls its reset(), in that order, returning None whatever they answered; the first exception stops the body with the state it left (writer untouched when reader.reset() raises)."
    source := "codecs.py:857-860"
    status := .proven, prop := ``RecResetSpec, thm := some ``recResetSpec_proven },
  { id := "unicodeobj-codecs-py-open", pyFile := "Lib/codecs.py"
    pyFns := ["open", "EncodedFile"]
    statement := "codecs.open calls warnings.warn first (raising under an error filter before anything else); with an encoding that is not None and 'b' not in mode (str substring test; TypeErrors for bytes, None, int modes) it opens with mode + 'b'; builtins.open(filename, mode, buffering) gets exactly those three arguments; with encoding None the file is returned; otherwise lookup(encoding), info.streamreader, info.streamwriter, StreamReaderWriter(file, sr, sw, errors), srw.encoding = encoding run in order and srw is returned, and any exception in them (BaseException included) closes the file and is re-raised, unless close() raises, whose exception propagates. EncodedFile defaults file_encoding to data_encoding, looks up data then file encoding, builds StreamRecoder(file, data.encode, data.decode, file.streamreader, file.streamwriter, errors), sets data_encoding then file_encoding and returns it."
    source := "open/EncodedFile docstrings (codecs.py:886-971): 'underlying encoded files are always opened in binary mode', '.encoding ... only available if an encoding was specified'"
    status := .proven, prop := ``CodecsOpenSpec, thm := some ``codecsOpenSpec_proven
    notes := "builtins.open, lookup, StreamReaderWriter/StreamRecoder (module globals) and warnings.warn are fallible hooks called with the exact arguments; the registry lookup itself is modelled in CodecsRegistry." }
]

end PyLean.UnicodeObj
