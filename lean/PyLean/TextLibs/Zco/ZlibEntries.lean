import PyLean.TextLibs.Zco.WrongZco
import PyLean.TextLibs.Bom.Wide32Entries
import PyLean.TextLibs.Zco.WrongZco1
import PyLean.TextLibs.Zco.WrongZco2

/-! Lib/encodings/zlib_codec.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def ZcoZlibFunctions : Prop := Law (ZcoCode zcoZ.compress) (zcoCode zcoZ.compress) ∧ Law (ZcoCode zcoZ.decompress) (zcoCode zcoZ.decompress) ∧ Law (ZcoMethod zcoZ.compress) (zcoMethod zcoZ.compress) ∧ Law (ZcoMethod zcoZ.decompress) (zcoMethod zcoZ.decompress)
theorem zcoZlibFunctions : ZcoZlibFunctions := ⟨law zcoCode_iff, law zcoCode_iff, law zcoMethod_iff, law zcoMethod_iff⟩
def ZcoZlibEncoder : Prop := Law (ZcoInit "compressobj" zcoZ.comp) (zcoInit "compressobj" zcoZ.comp) ∧ Law (ZcoFeed "compressobj" "compress") (zcoFeed "compressobj" "compress") ∧ Law (ZcoReset "compressobj" zcoZ.comp) (zcoReset "compressobj" zcoZ.comp)
theorem zcoZlibEncoder : ZcoZlibEncoder := ⟨law zcoInit_iff, law zcoFeed_iff, law zcoReset_iff⟩
def ZcoZlibDecoder : Prop := Law (ZcoInit "decompressobj" zcoZ.decomp) (zcoInit "decompressobj" zcoZ.decomp) ∧ Law (ZcoFeed "decompressobj" "decompress") (zcoFeed "decompressobj" "decompress") ∧ Law (ZcoReset "decompressobj" zcoZ.decomp) (zcoReset "decompressobj" zcoZ.decomp)
theorem zcoZlibDecoder : ZcoZlibDecoder := ⟨law zcoInit_iff, law zcoFeed_iff, law zcoReset_iff⟩
def ZcoZlibEntry : Prop := Law (ZcoEntry true "zlib" "zlib_encode" "zlib_decode") (zcoEntry true "zlib" "zlib_encode" "zlib_decode")
theorem zcoZlibEntry : ZcoZlibEntry := law zcoEntry_iff

def zcoZFrame : String := " Limits that all entries of this file share: the functions and classes of zlib and codecs.CodecInfo are calls of the outside with their arguments, whose answers may be anything and which may raise anything: so these laws say what is asked of them and what becomes of the answers, and not how data is compressed. self is an object of the outside: an attribute of it that is read may give anything or raise. An input is bytes, a bytearray, a text, None, a number, a tuple or a list, or an object of the outside, which is asked for its length; the real functions refuse what has no buffer by themselves. errors is a text, None or another value, or an object whose == is asked; an instance of a subclass of str is compared as its text. The assert statements are those of a Python without the option -O, which leaves them out. The two parts that are added are bytes, or other values with the answer or TypeError of their +, or objects that are asked. An exception of any step goes on, and what would come after it is not done, unless the entry says otherwise: an attribute that was set stays set. An exception is known by its class names and its text; its __context__ is not modelled. `None.` at the end of a sentence says what the method gives. "
def zcoZTried : String := " Difftest: difftest/textlibs_zipcodecs.py: the real function runs with self, compressors and decompressors as objects that write down each call, and with stand-ins for the modules, which give or raise something made at random: no data is compressed, and the python3 of the test has no _bz2. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def zcoZEntries : List Entry := [
  { id := "zipcodec-zlib-functions", pyFile := "Lib/encodings/zlib_codec.py", pyFns := ["zlib_encode", "zlib_decode", "Codec.encode", "Codec.decode"]
    statement := "zlib_encode(input, errors='strict'): AssertionError() when errors == 'strict' is not true, before anything else. The answer is the tuple (R, len(input)) with R = zlib.compress(input), which is called first; len(input) is asked then, and is the length of what was given, not of R. zlib_decode(input, errors='strict'): the same with zlib.decompress(input). Codec.encode(input, errors='strict') is zlib_encode(input, errors), and Codec.decode(input, errors='strict') is zlib_decode(input, errors); self is not looked at."
    source := "Lib/encodings/zlib_codec.py:13-25", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.ZcoZlibFunctions, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.zcoZlibFunctions
    notes := "Zco/Model.lean. Wrong functions refuted (Zco/WrongZco1.lean): zcoCode_wrong1 to 4, zcoMethod_wrong1 to 4." ++ utFrame ++ whFrame ++ zcoZFrame ++ zcoZTried },
  { id := "zipcodec-zlib-encoder", pyFile := "Lib/encodings/zlib_codec.py", pyFns := ["IncrementalEncoder.__init__", "IncrementalEncoder.encode", "IncrementalEncoder.reset"]
    statement := "IncrementalEncoder(errors='strict'): AssertionError() when errors == 'strict' is not true, before anything else. Then self.errors = errors and self.compressobj = zlib.compressobj(), a new one; None. encode(input, final=False): when final is not true, self.compressobj.compress(input); when it is, c = self.compressobj.compress(input), then f = self.compressobj.flush(), with compressobj read again, and the answer is c + f. reset(): self.compressobj = zlib.compressobj(). None."
    source := "Lib/encodings/zlib_codec.py:27-41", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.ZcoZlibEncoder, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.zcoZlibEncoder
    notes := "Zco/Model.lean. Behind flush() the compressor is spent, and encode() does not make a new one: this is for reset(). Wrong functions refuted (Zco/WrongZco1.lean): zcoInit_wrong1 to 5, zcoFeed_wrong1 to 6, zcoReset_wrong1 to 4." ++ utFrame ++ whFrame ++ zcoZFrame ++ zcoZTried },
  { id := "zipcodec-zlib-decoder", pyFile := "Lib/encodings/zlib_codec.py", pyFns := ["IncrementalDecoder.__init__", "IncrementalDecoder.decode", "IncrementalDecoder.reset"]
    statement := "IncrementalDecoder(errors='strict'): AssertionError() when errors == 'strict' is not true, before anything else. Then self.errors = errors and self.decompressobj = zlib.decompressobj(), a new one; None. decode(input, final=False): when final is not true, self.decompressobj.decompress(input); when it is, c = self.decompressobj.decompress(input), then f = self.decompressobj.flush(), with decompressobj read again, and the answer is c + f. reset(): self.decompressobj = zlib.decompressobj(). None."
    source := "Lib/encodings/zlib_codec.py:43-57", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.ZcoZlibDecoder, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.zcoZlibDecoder
    notes := "Zco/Model.lean. Wrong functions refuted (Zco/WrongZco1.lean): zcoInit_wrong1 to 5, zcoFeed_wrong1 to 6, zcoReset_wrong1 to 4." ++ utFrame ++ whFrame ++ zcoZFrame ++ zcoZTried },
  { id := "zipcodec-zlib-entry", pyFile := "Lib/encodings/zlib_codec.py", pyFns := ["getregentry"]
    statement := "getregentry(): codecs.CodecInfo(name='zlib', encode=zlib_encode, decode=zlib_decode, incrementalencoder=IncrementalEncoder, incrementaldecoder=IncrementalDecoder, streamreader=StreamReader, streamwriter=StreamWriter, _is_text_encoding=False), with the functions and classes of this file."
    source := "Lib/encodings/zlib_codec.py:67-77", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.ZcoZlibEntry, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.zcoZlibEntry
    notes := "Zco/Model.lean. Wrong functions refuted (Zco/WrongZco1.lean, Zco/WrongZco2.lean): zcoEntry_wrong1 to 4." ++ utFrame ++ whFrame ++ zcoZFrame ++ zcoZTried }
]
end PyLean.TextLibs
