import PyLean.Registry
import PyLean.UnicodeObj.CodecsPyMaps

/-! Registry entries for the codec base classes and helpers of `Lib/codecs.py`
(`CodecInfo`, the incremental coders, `iterencode`/`iterdecode`, the charmap helpers). -/

namespace PyLean.UnicodeObj

open PyLean.Registry PyLean.UnicodeObj.CodecsPy

def codecsPyEntries : List Entry := [
  { id := "unicodeobj-codecs-py-codecinfo-new", pyFile := "Lib/codecs.py"
    pyFns := ["CodecInfo.__new__"]
    statement := "For every cls and arguments, CodecInfo.__new__ refuses a non-type and a non-tuple type with tuple.__new__'s TypeError, fails at the first store (self.name) on an instance without __dict__, and otherwise returns the non-exact tuple (encode, decode, streamreader, streamwriter) whose __dict__ is exactly name, encode, decode, incrementalencoder, incrementaldecoder, streamwriter, streamreader, then _is_text_encoding only when that argument is not None; read through any world, that object satisfies the reviewed ItemsMatchAttrs and the registry's text check takes the truth of _is_text_encoding or the class default True."
    source := "codecs.rst, CodecInfo; invariant: the attributes the C API reads"
    status := .proven, prop := ``CodecInfoNewSpec, thm := some ``codecInfoNewSpec_proven
    notes := "Argument binding (missing or extra arguments) is the call machinery's. A class overriding __setattr__ is out of scope (CodecsPyBase)." },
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
    statement := "iter(rng) failures propagate; when the iterator yields xs then ends and every element hashes, the result has, for keys whose == is an equivalence, one key per class of xs in first-appearance order mapped to the last element equal to it; the first unhashable element raises 'cannot use T as a dict key (...)' (other __hash__ exceptions unchanged) and stops the loop."
    source := "make_identity_dict docstring"
    status := .proven, prop := ``IdentityDictSpec, thm := some ``identityDictSpec_proven
    notes := "Key == is taken as an equivalence that agrees with __hash__ and does not raise (CodecsPyBase); the IYields clause assumes element hashes without side effects." },
  { id := "unicodeobj-codecs-py-encoding-map", pyFile := "Lib/codecs.py"
    pyFns := ["make_encoding_map"]
    statement := "Exceptions from decoding_map.items() and its iteration propagate; for items that are pairs (k, v) and targets that hash, the result has, for keys whose == is an equivalence, one key per class of targets in first-appearance order, mapped to its single source or to None when two or more items map to it; a malformed item or an unhashable target stops the loop with the unpacking or dict_unhashable_type error."
    source := "make_encoding_map docstring: 'If a target mapping in the decoding map occurs multiple times, then that target is mapped to None'"
    status := .proven, prop := ``EncodingMapSpec, thm := some ``encodingMapSpec_proven
    notes := "Key == is taken as an equivalence (CodecsPyBase)." }
]

end PyLean.UnicodeObj
