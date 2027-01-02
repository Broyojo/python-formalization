import PyLean.TextLibs.Lzb.WrongZstd
import PyLean.TextLibs.Lzb.ZfileEntries
import PyLean.TextLibs.Lzb.WrongZstd1
import PyLean.TextLibs.Lzb.WrongZstd2
import PyLean.TextLibs.Lzb.WrongZstd3
import PyLean.TextLibs.Lzb.WrongZstd4
import PyLean.TextLibs.Lzb.WrongZstd5

/-! Lib/compression/zstd/__init__.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def LzsFrames : Prop := Law LzsInfo lzsInfo ∧ Law LzsShow lzsShow ∧ Law LzsFixed lzsFixed ∧ Law LzsHead lzsHead
theorem lzsFrames : LzsFrames := ⟨law lzsInfo_iff, law lzsShow_iff, law lzsFixed_iff, law lzsHead_iff⟩
def LzsDicts : Prop := Law LzsTrain lzsTrain ∧ Law LzsFinal lzsFinal
theorem lzsDicts : LzsDicts := ⟨law lzsTrain_iff, law lzsFinal_iff⟩
def LzsOnce : Prop := Law LzsPack lzsPack ∧ Law LzsUnpack lzsUnpack
theorem lzsOnce : LzsOnce := ⟨law lzsPack_iff, law lzsUnpack_iff⟩
def LzsBoundsHere : Prop := Law (LzsBounds true) (lzsBounds true) ∧ Law (LzsBounds false) (lzsBounds false)
theorem lzsBoundsHere : LzsBoundsHere := ⟨law lzsBounds_iff, law lzsBounds_iff⟩

def lzZinitFrame : String := " Limits that all entries of this file share: self, a file, a buffer, a compressor, a decompressor and a memoryview are objects of the outside, whose attributes, methods, length, truth and operators may give or raise anything, each time that they are asked. What a body reads of self or calls on self is asked of self, so that the laws hold for a subclass too, and they say what is asked of the compression library, and not what it does. Functions of other modules and classes that are made (the compressors and decompressors, open(), io, memoryview()) are calls of the outside with their arguments. Numbers are compared and added by value, a float and nan included; `<`, `==`, `+` and the like are asked of an object of the outside. Of two objects the left one is asked, where Python asks the right one first when its class is a subclass of that of the left one. An object of the outside is no instance of int, str, bytes, bytearray or dict. An exception of any step goes on, and what would come after it is not done, unless the entry says otherwise. An exception is known by its class names and its text; its __context__ is not modelled. A call that is made while an exception is handled, in an except or a finally clause, has that exception in the log (sys.exception()); reading or setting an attribute and asking for a truth there are logged without it. `None.` at the end of a sentence says what the method gives."
def lzZinitTried : String := " Difftest: difftest/textlibs_lzbfiles.py: the real function runs with self, files, buffers, compressors and decompressors as objects that write down each call and give or raise something made at random. No file is opened and nothing is compressed. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def lzZinitEntries : List Entry := [
  { id := "zstd-frame-info", pyFile := "Lib/compression/zstd/__init__.py", pyFns := ["FrameInfo.__init__", "FrameInfo.__repr__", "FrameInfo.__setattr__", "get_frame_info"]
    statement := "FrameInfo(decompressed_size, dictionary_id): super().__setattr__('decompressed_size', decompressed_size) and then super().__setattr__('dictionary_id', dictionary_id), because the __setattr__() of the class itself refuses. repr(f): 'FrameInfo(decompressed_size=X, dictionary_id=Y)', with X and Y the format() of the two attributes, which for a str has no quotes. f.name = value: always an AttributeError \"can't set attribute R\", with R the repr() of the name; value is not looked at, and nothing changes. get_frame_info(frame_buffer): FrameInfo(*T) with T = _zstd.get_frame_info(frame_buffer)."
    source := "Lib/compression/zstd/__init__.py:49-76", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.LzsFrames, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.lzsFrames
    notes := "Lzb/Zstd.lean. Wrong functions refuted (Lzb/WrongZstd3.lean): lzsInfo_wrong1 to 4, lzsShow_wrong1 to 4, lzsFixed_wrong1 to 4, lzsHead_wrong1 to 4." ++ utFrame ++ whFrame ++ lzZinitFrame ++ lzZinitTried },
  { id := "zstd-dictionaries", pyFile := "Lib/compression/zstd/__init__.py", pyFns := ["train_dict", "finalize_dict"]
    statement := "train_dict(samples, dict_size): a TypeError 'dict_size must be an int object, not Q.', with Q the name of the type of dict_size in quotes, when it is no int; a bool is one. S is a tuple of the members of samples, D = b''.join(S), which is a TypeError for a member that is not bytes-like, and N the tuple of _nbytes() of each member, by the law of zstd-file-write; a StopIteration of one of these becomes a RuntimeError 'generator raised StopIteration'. A ValueError \"samples contained no data; can't train dictionary.\" when D is empty. Else ZstdDict(_zstd.train_dict(D, N, dict_size)). finalize_dict(zstd_dict, /, samples, dict_size, level), in this order: a TypeError 'zstd_dict argument should be a ZstdDict object.', 'dict_size argument should be an int object.' and 'level argument should be an int object.' when they are not. S, D and N as above, a ValueError \"The samples are empty content, can't finalize the dictionary.\" when D is empty, and else ZstdDict(_zstd.finalize_dict(zstd_dict.dict_content, D, N, dict_size, level))."
    source := "Lib/compression/zstd/__init__.py:79-135", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.LzsDicts, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.lzsDicts
    notes := "Lzb/Zstd.lean. Whether an object is a ZstdDict is asked of the outside. The names of the types of objects are a part of the argument, kind. Q is the __qualname__ of the type, and its repr() here; in the text of join() the name is the tp_name of the type. One run needs one of the two for an object, so that kind stands for both. Wrong functions refuted (Lzb/WrongZstd4.lean): lzsTrain_wrong1 to 7, lzsFinal_wrong1 to 9." ++ utFrame ++ whFrame ++ lzZinitFrame ++ lzZinitTried },
  { id := "zstd-once", pyFile := "Lib/compression/zstd/__init__.py", pyFns := ["compress", "decompress"]
    statement := "compress(data, level=None, options=None, zstd_dict=None): ZstdCompressor(level=level, options=options, zstd_dict=zstd_dict).compress(data, mode=2), where 2 is FLUSH_FRAME. decompress(data, zstd_dict=None, options=None) goes in turns: P = ZstdDecompressor(options=options, zstd_dict=zstd_dict), and P.decompress(data) is put to the results. A ZstdError 'Compressed data ended before the end-of-stream marker was reached' when P.eof is not true. data = P.unused_data, and the turns end when that is not true. The answer is b''.join() of the results, which is a TypeError for a member that is not bytes-like. An exception of decompress() goes on in each turn, so that garbage behind a frame is an error, where lzma.decompress() and bz2.decompress() pass over it. An empty data is given to the decompressor too. A frame that is cut off is the ZstdError here, where ZstdFile.read() raises an EOFError."
    source := "Lib/compression/zstd/__init__.py:138-174", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.LzsOnce, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.lzsOnce
    notes := "Lzb/Zstd.lean. Not covered: unused_data that never comes to an end, for which the model gives no outcome. Wrong functions refuted (Lzb/WrongZstd4.lean): lzsPack_wrong1 to 4, lzsUnpack_wrong1 to 6." ++ utFrame ++ whFrame ++ lzZinitFrame ++ lzZinitTried },
  { id := "zstd-bounds", pyFile := "Lib/compression/zstd/__init__.py", pyFns := ["CompressionParameter.bounds", "DecompressionParameter.bounds"]
    statement := "p.bounds(): what _zstd.get_param_bounds(p.value, is_compress=C) gives, with C = True for a CompressionParameter and C = False for a DecompressionParameter."
    source := "Lib/compression/zstd/__init__.py:203-208, 216-221", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.LzsBoundsHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.lzsBoundsHere
    notes := "Lzb/Zstd.lean. Wrong functions refuted (Lzb/WrongZstd4.lean, Lzb/WrongZstd5.lean): lzsBounds_wrong1 to 4." ++ utFrame ++ whFrame ++ lzZinitFrame ++ lzZinitTried }
]
end PyLean.TextLibs
