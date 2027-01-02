import PyLean.TextLibs.Zco.WrongZco
import PyLean.TextLibs.Zco.ZlibEntries
import PyLean.TextLibs.Zco.WrongZco1
import PyLean.TextLibs.Zco.WrongZco2

/-! Lib/encodings/bz2_codec.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def ZcoBz2Functions : Prop := Law (ZcoCode zcoB.compress) (zcoCode zcoB.compress) ∧ Law (ZcoCode zcoB.decompress) (zcoCode zcoB.decompress) ∧ Law (ZcoMethod zcoB.compress) (zcoMethod zcoB.compress) ∧ Law (ZcoMethod zcoB.decompress) (zcoMethod zcoB.decompress)
theorem zcoBz2Functions : ZcoBz2Functions := ⟨law zcoCode_iff, law zcoCode_iff, law zcoMethod_iff, law zcoMethod_iff⟩
def ZcoBz2Encoder : Prop := Law (ZcoInit "compressobj" zcoB.comp) (zcoInit "compressobj" zcoB.comp) ∧ Law (ZcoFeed "compressobj" "compress") (zcoFeed "compressobj" "compress") ∧ Law (ZcoReset "compressobj" zcoB.comp) (zcoReset "compressobj" zcoB.comp)
theorem zcoBz2Encoder : ZcoBz2Encoder := ⟨law zcoInit_iff, law zcoFeed_iff, law zcoReset_iff⟩
def ZcoBz2Decoder : Prop := Law (ZcoInit "decompressobj" zcoB.decomp) (zcoInit "decompressobj" zcoB.decomp) ∧ Law ZcoTake zcoTake ∧ Law (ZcoReset "decompressobj" zcoB.decomp) (zcoReset "decompressobj" zcoB.decomp)
theorem zcoBz2Decoder : ZcoBz2Decoder := ⟨law zcoInit_iff, law zcoTake_iff, law zcoReset_iff⟩
def ZcoBz2Entry : Prop := Law (ZcoEntry false "bz2" "bz2_encode" "bz2_decode") (zcoEntry false "bz2" "bz2_encode" "bz2_decode")
theorem zcoBz2Entry : ZcoBz2Entry := law zcoEntry_iff

def zcoBFrame : String := " Limits that all entries of this file share: the functions and classes of bz2 and codecs.CodecInfo are calls of the outside with their arguments, whose answers may be anything and which may raise anything: so these laws say what is asked of them and what becomes of the answers, and not how data is compressed. self is an object of the outside: an attribute of it that is read may give anything or raise. An input is bytes, a bytearray, a text, None, a number, a tuple or a list, or an object of the outside, which is asked for its length; the real functions refuse what has no buffer by themselves. errors is a text, None or another value, or an object whose == is asked; an instance of a subclass of str is compared as its text. The assert statements are those of a Python without the option -O, which leaves them out. The two parts that are added are bytes, or other values with the answer or TypeError of their +, or objects that are asked. An exception of any step goes on, and what would come after it is not done, unless the entry says otherwise: an attribute that was set stays set. An exception is known by its class names and its text; its __context__ is not modelled. `None.` at the end of a sentence says what the method gives. "
def zcoBTried : String := " Difftest: difftest/textlibs_zipcodecs.py: the real function runs with self, compressors and decompressors as objects that write down each call, and with stand-ins for the modules, which give or raise something made at random: no data is compressed, and the python3 of the test has no _bz2. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def zcoBEntries : List Entry := [
  { id := "zipcodec-bz2-functions", pyFile := "Lib/encodings/bz2_codec.py", pyFns := ["bz2_encode", "bz2_decode", "Codec.encode", "Codec.decode"]
    statement := "bz2_encode(input, errors='strict'): AssertionError() when errors == 'strict' is not true, before anything else. The answer is the tuple (R, len(input)) with R = bz2.compress(input), which is called first; len(input) is asked then, and is the length of what was given, not of R. bz2_decode(input, errors='strict'): the same with bz2.decompress(input). Codec.encode(input, errors='strict') is bz2_encode(input, errors), and Codec.decode(input, errors='strict') is bz2_decode(input, errors); self is not looked at."
    source := "Lib/encodings/bz2_codec.py:15-27", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.ZcoBz2Functions, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.zcoBz2Functions
    notes := "Zco/Model.lean. Wrong functions refuted (Zco/WrongZco1.lean): zcoCode_wrong1 to 4, zcoMethod_wrong1 to 4." ++ utFrame ++ whFrame ++ zcoBFrame ++ zcoBTried },
  { id := "zipcodec-bz2-encoder", pyFile := "Lib/encodings/bz2_codec.py", pyFns := ["IncrementalEncoder.__init__", "IncrementalEncoder.encode", "IncrementalEncoder.reset"]
    statement := "IncrementalEncoder(errors='strict'): AssertionError() when errors == 'strict' is not true, before anything else. Then self.errors = errors and self.compressobj = bz2.BZ2Compressor(), a new one; None. encode(input, final=False): when final is not true, self.compressobj.compress(input); when it is, c = self.compressobj.compress(input), then f = self.compressobj.flush(), with compressobj read again, and the answer is c + f. reset(): self.compressobj = bz2.BZ2Compressor(). None."
    source := "Lib/encodings/bz2_codec.py:29-43", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.ZcoBz2Encoder, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.zcoBz2Encoder
    notes := "Zco/Model.lean. Behind flush() the compressor is spent, and encode() does not make a new one: this is for reset(). Wrong functions refuted (Zco/WrongZco1.lean): zcoInit_wrong1 to 5, zcoFeed_wrong1 to 6, zcoReset_wrong1 to 4." ++ utFrame ++ whFrame ++ zcoBFrame ++ zcoBTried },
  { id := "zipcodec-bz2-decoder", pyFile := "Lib/encodings/bz2_codec.py", pyFns := ["IncrementalDecoder.__init__", "IncrementalDecoder.decode", "IncrementalDecoder.reset"]
    statement := "IncrementalDecoder(errors='strict'): AssertionError() when errors == 'strict' is not true, before anything else. Then self.errors = errors and self.decompressobj = bz2.BZ2Decompressor(), a new one; None. decode(input, final=False): self.decompressobj.decompress(input); when this, or reading decompressobj, raises an EOFError, as the decompressor does behind the end of its stream, the answer is '', which is a text and no bytes. Every other exception goes on. final is not looked at, so that a stream that was cut is no error. reset(): self.decompressobj = bz2.BZ2Decompressor(). None."
    source := "Lib/encodings/bz2_codec.py:45-58", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.ZcoBz2Decoder, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.zcoBz2Decoder
    notes := "Zco/Model.lean. Wrong functions refuted (Zco/WrongZco1.lean): zcoInit_wrong1 to 5, zcoTake_wrong1 to 4, zcoReset_wrong1 to 4." ++ utFrame ++ whFrame ++ zcoBFrame ++ zcoBTried },
  { id := "zipcodec-bz2-entry", pyFile := "Lib/encodings/bz2_codec.py", pyFns := ["getregentry"]
    statement := "getregentry(): codecs.CodecInfo(name='bz2', encode=bz2_encode, decode=bz2_decode, incrementalencoder=IncrementalEncoder, incrementaldecoder=IncrementalDecoder, streamwriter=StreamWriter, streamreader=StreamReader, _is_text_encoding=False), with the functions and classes of this file."
    source := "Lib/encodings/bz2_codec.py:68-78", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.ZcoBz2Entry, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.zcoBz2Entry
    notes := "Zco/Model.lean. Wrong functions refuted (Zco/WrongZco1.lean, Zco/WrongZco2.lean): zcoEntry_wrong1 to 4." ++ utFrame ++ whFrame ++ zcoBFrame ++ zcoBTried }
]
end PyLean.TextLibs
