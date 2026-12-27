import PyLean.Registry
import PyLean.TextLibs.Wv.Leak
import PyLean.TextLibs.Wv.Wrong

/-! Registry entries of Lib/wave.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.Registry PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
namespace Wv
def SwapOf : Prop := SwapSpec byteswap
theorem swapOf_proven : SwapOf := swap_proven
def Chunks : Prop := ∀ (U : Type) (F : In U), (Only (ChunkInitSteps F) fun a => chunkInit F a.align a.bigendian a.inclheader) ∧ (Only (NameSteps (U := U)) fun _ => chunkName) ∧ (Only (SeekSteps F) fun a => chunkSeek F a.1 a.2) ∧
  (Only (TellSteps (U := U)) fun _ => chunkTell) ∧ Only (ReadSteps F) (chunkRead F) ∧ (∀ n, Only (SkipSteps F n) fun _ => chunkSkip F n) ∧ ∀ n, Only (CloseSteps F n) fun _ => chunkClose F n
theorem chunks_proven : Chunks := fun _ F => ⟨chunkInit_only F, chunkName_only, chunkSeek_only F, chunkTell_only, chunkRead_only F, chunkSkip_only F, chunkClose_only F⟩
def ReadOpen : Prop := ∀ (U : Type) (F : Fl U) (n : Nat), (Only (FmtSteps F.toIn) fun _ => readFmt F.toIn) ∧ (Only (InitSteps n F.toIn) fun _ => readInit n F.toIn) ∧ Only (NewSteps n F) (readNew n F)
theorem readOpen_proven : ReadOpen := fun _ F n => ⟨readFmt_only _, readInit_only n _, readNew_only n F⟩
def ReadMethods : Prop := GivesOne ∧ ∀ (U : Type) (F : Fl U), (Only (RCloseSteps F) fun _ => readClose F) ∧ (Only (RCloseSteps F) fun _ => readDel F) ∧ (Only (RCloseSteps F) fun _ => readExit F) ∧
  (Only (RewindSteps (U := U)) fun _ => rewind) ∧ Only (SetposSteps (U := U)) setpos ∧ ∀ big, Only (FramesSteps big F.toIn) (readframes big F.toIn)
theorem readMethods_proven : ReadMethods := ⟨givesOne, fun _ F => ⟨readClose_only F, readClose_only F, readClose_only F, rewind_only, setpos_only, fun big => readframes_only big _⟩⟩
def WriteSet : Prop := ∀ U : Type, Only (Setter (U := U) ChannelsRule) setnchannels ∧ Only (Setter (U := U) WidthRule) setsampwidth ∧ Only (Setter (U := U) RateRule) setframerate ∧ Only (Setter (U := U) NframesRule) setnframes ∧
  (Only (Setter (U := U) ComptypeRule) fun a => setcomptype a.1 a.2) ∧ Only (Setter (U := U) FormatRule) setformat ∧ Only (Setter (U := U) ParamsRule) setparams
theorem writeSet_proven : WriteSet := fun _ => ⟨setnchannels_only, setsampwidth_only, setframerate_only, setnframes_only, setcomptype_only, setformat_only, setparams_only⟩
def WriteGet : Prop := WGivesOne ∧ ∀ U : Type, (Only (Needs (U := U) Wr.nch "number of channels not set") fun _ => wGetnchannels) ∧ (Only (Needs (U := U) Wr.width "sample width not set") fun _ => wGetsampwidth) ∧
  (Only (Needs (U := U) Wr.rate "frame rate not set") fun _ => wGetframerate) ∧ (Only (Has (U := U) Wr.comptype "_comptype") fun _ => wGetcomptype) ∧ (Only (Has (U := U) Wr.compname "_compname") fun _ => wGetcompname) ∧
  Only (WParamsSteps (U := U)) fun _ => wGetparams
theorem writeGet_proven : WriteGet := ⟨wGivesOne, fun _ => ⟨getSet_only _ _, getSet_only _ _, getSet_only _ _, wGetcomptype_only, wGetcompname_only, wGetparams_only⟩⟩
def WriteFile : Prop := ∀ (U : Type) (F : Fl U), (Only (WInitSteps (U := U)) fun _ => writeInit) ∧ Only (WNewSteps F) (writeNew F) ∧ Only (HeaderSteps F) (writeHeader F) ∧ Only (EnsureSteps F) (ensureHeader F) ∧
  (Only (PatchSteps F) fun _ => patchHeader F) ∧ (∀ big, Only (RawSteps big F) (writeRaw big F)) ∧ (∀ big, Only (FramesWSteps big F) (writeframes big F)) ∧ (Only (WCloseSteps F) fun _ => writeClose F) ∧
  (Only (WCloseSteps F) fun _ => writeExit F) ∧ Only (WCloseSteps F) fun _ => writeDel F
theorem writeFile_proven : WriteFile := fun _ F => ⟨writeInit_only, writeNew_only F, writeHeader_only F, ensureHeader_only F, patchHeader_only F, fun b => writeRaw_only b F, fun b => writeframes_only b F, writeClose_only F, writeClose_only F, writeClose_only F⟩
def OpenOnly : Prop := ∀ (U : Type) (F : Fl U) (n : Nat), Only (OpenSteps n F) fun a => waveOpen n F a.1 a.2
theorem openOnly_proven : OpenOnly := fun _ F n => waveOpen_only n F
end Wv

def wvScope : String := "TextLibs/Wv/Base.lean, Chunk.lean, Read.lean, Write.lean, WriteSpec.lean. A file is any object whose read, write, seek, tell, flush, close, truth and mode are steps: each can give any value of its type, also fewer or more bytes than were asked for, raise any exception and change everything outside, but not the attributes of the object whose method runs. Subclasses that override methods are out of scope. The statement says every call of the file in its order, and holds for only one function. Difftest: difftest/textlibs_wave.py, over files that take each step from a tape. "

def wvEntries : List Entry := [
  { id := "wv-byteswap", pyFile := "Lib/wave.py", pyFns := ["_byteswap"]
    statement := "For data of whole words, each of width bytes, _byteswap gives the words in their order, each backwards. If the last word is not whole it raises IndexError 'bytearray index out of range'; for the width 0 ValueError 'range() arg 3 must not be zero'."
    source := "Lib/wave.py:107-114", status := .proven
    prop := ``Wv.SwapOf, thm := some ``Wv.swapOf_proven
    notes := wvScope ++ "The width is a natural number; for a negative one the outcome is as long as data and all 0, which is not modelled, and no caller gives one. Wrong functions, refuted in Wrong.lean swap_wrong: data as it is; all of it backwards; a last word that is not whole left as it is." },
  { id := "wv-chunk", pyFile := "Lib/wave.py", pyFns := ["_Chunk.__init__", "_Chunk.getname", "_Chunk.seek", "_Chunk.tell", "_Chunk.read", "_Chunk.skip", "_Chunk.close"]
    statement := "__init__ reads 4 bytes, the name, EOFError if fewer come; then 4, the size, big-endian if bigendian, 8 less if inclheader, EOFError if fewer come or the read raises struct.error; then the chunk starts at tell(), or has no place if tell raises AttributeError or OSError. getname gives the name. seek, tell, read and skip raise ValueError 'I/O operation on closed file' for a closed chunk. seek raises OSError 'cannot seek' without a place, bare RuntimeError if the place meant (from the start, for whence 1 from size_read, for 2 from the end) is under 0 or over the size, else calls file.seek(offset + pos, 0) and then stores pos. tell gives size_read. read gives b'' without a read if size_read is at or over the size; else it asks the file once for size bytes, or for all that are left if size is negative or more than that; it counts the bytes that come and gives them; if the count is then just an odd size and align is set, it reads one byte more, counts and drops it. skip calls file.seek(rest, 1), one more for an odd size and align, and counts that; if this raises OSError, or without a place, it reads in parts of at most 8192 bytes until size_read is at the size, and raises EOFError when a part is empty. close does nothing for a closed chunk; else it calls skip, and the chunk is closed afterwards, also after an exception, which goes out."
    source := "Lib/wave.py:118-225", status := .proven
    prop := ``Wv.Chunks, thm := some ``Wv.chunks_proven
    notes := wvScope ++ "A chunk is a record, its file is not changed by close; that close sets closed and not file to None is in the source. The loop of skip has a bound n, and more passes are modelFuel. Wrong functions, three or more for each method and one for getname, are refuted in Wrong.lean chunk*_wrong." },
  { id := "wv-read-open", pyFile := "Lib/wave.py", pyFns := ["Wave_read._read_fmt_chunk", "Wave_read.initfp", "Wave_read.__init__"]
    statement := "_read_fmt_chunk reads 14 bytes, little-endian: format, channels, rate, and two numbers that are not looked at; Error 'unknown format: n' unless the format is 1, 3 or 0xFFFE; then 2 bytes, the bits of a sample; for 0xFFFE 8 bytes and then 16, and Error 'unknown extended format: <uuid>' unless these are the id of PCM; EOFError if fewer bytes come at any of these; then the sample width is (bits + 7) // 8, Error 'bad sample width' if it is 0, and Error 'bad # of channels' if there are none. initfp makes a little-endian chunk of the file: Error 'file does not start with RIFF id', or 'not a WAVE file' if its first 4 bytes are others. Then, inside of it, chunk after chunk: 'fmt ' is read as above and its rest skipped, and the last one before the data counts; the first 'data' ends the loop, with Error 'data chunk before fmt chunk' without a format; others are skipped; a chunk header that does not fit in ends the loop. Error 'fmt chunk and/or data chunk missing' without a format or data. The number of frames is the size of the data by that of a frame, rounded down. __init__ opens a str, bytes or path with mode 'rb'; after any exception of initfp such a file, and no other, is closed, and the exception goes out, or that of close."
    source := "Lib/wave.py:263-305, 389-423", status := .proven
    prop := ``Wv.ReadOpen, thm := some ``Wv.readOpen_proven
    notes := wvScope ++ "The argument of the constructor is a path or not, which isinstance decides. That __del__ of an object whose constructor has raised closes a path's file once more is not in the statement (the interpreter drops the object then); an exception of that is only printed. n bounds the passes. Wrong functions: Wrong.lean readFmt_wrong, readInit_wrong, readNew_wrong." },
  { id := "wv-read-methods", pyFile := "Lib/wave.py", pyFns := ["Wave_read.__del__", "Wave_read.__enter__", "Wave_read.__exit__", "Wave_read.getfp", "Wave_read.rewind", "Wave_read.close", "Wave_read.tell", "Wave_read.getnchannels", "Wave_read.getnframes", "Wave_read.getsampwidth", "Wave_read.getframerate", "Wave_read.getformat", "Wave_read.getcomptype", "Wave_read.getcompname", "Wave_read.getparams", "Wave_read.setpos", "Wave_read.readframes"]
    statement := "__enter__ gives the object; getfp the RIFF chunk, or None after close; tell, getnchannels, getnframes, getsampwidth, getframerate and getformat the attribute; getcomptype 'NONE', getcompname 'not compressed'; getparams the six in the order channels, width, rate, frames, type, name; none of them changes anything or asks the file. rewind makes the position 0 and the next read seek, and gives None. setpos raises Error 'position not in range' and changes nothing for pos under 0 or over the number of frames, else stores pos and makes the next read seek. readframes, after setpos or rewind, moves the data chunk to its start, then to position * size of a frame if that is not 0; gives b'' for 0 frames; else what the data chunk gives for nframes * size of a frame bytes, each sample turned on a big-endian machine; and the position goes on by the whole frames in that. close makes getfp None; then, if the object has opened the file, forgets it and closes it, once. __exit__ and __del__ do the same as close, and give None."
    source := "Lib/wave.py:307-383", status := .proven
    prop := ``Wv.ReadMethods, thm := some ``Wv.readMethods_proven
    notes := wvScope ++ "readframes is the composition of the methods of two chunks, whose statements are wv-chunk; that they are the model's functions here is why the exceptions of a closed or short chunk are not said again. pos and nframes are ints; other numbers are out of scope. _convert is always None in this version. After close the data chunk can still be read, as in CPython. Wrong functions: Wrong.lean gives_wrong, getparams_wrong, rewind_wrong, setpos_wrong, readframes_wrong, readClose_wrong; the constant bodies have one." },
  { id := "wv-write-set", pyFile := "Lib/wave.py", pyFns := ["Wave_write.setnchannels", "Wave_write.setsampwidth", "Wave_write.setframerate", "Wave_write.setnframes", "Wave_write.setcomptype", "Wave_write.setformat", "Wave_write.setparams"]
    statement := "Each raises Error 'cannot change parameters after starting to write' and changes nothing if bytes of audio have been written, whatever its argument. Else setnchannels stores a number of at least 1, or Error 'bad # of channels'; setsampwidth 4 or 8 for the float format and 1 to 4 for PCM, or Error 'unsupported sample width for IEEE float format', 'bad sample width'; setframerate int(round(rate)) if that is positive, or Error 'bad frame rate', and an exception of round or int goes out; setnframes any number; setcomptype type and name, or Error 'unsupported compression type' unless the type is 'NONE'; setformat 1 or 3, or Error 'unsupported wave format', or Error for 3 if a width other than 4 and 8 is already set. setparams takes 6 items, for PCM, or 7 with the format, ValueError for another number; it sets the channels, the format, the width, the rate, the frames and the compression in this order, and the first error leaves those before it stored."
    source := "Lib/wave.py:494-499, 506-514, 521-527, 534-537, 542-557, 568-581", status := .proven
    prop := ``Wv.WriteSet, thm := some ``Wv.writeSet_proven
    notes := wvScope ++ "Numbers are ints; setframerate gets the outcome of int(round(framerate)), and in setparams the rate is an int already. The text of ValueError for the wrong number of items is that of the two unpackings, for seven or fewer and for more. Wrong functions: Wrong.lean set*_wrong, three for each." },
  { id := "wv-write-get", pyFile := "Lib/wave.py", pyFns := ["Wave_write.getnchannels", "Wave_write.getsampwidth", "Wave_write.getframerate", "Wave_write.getnframes", "Wave_write.getformat", "Wave_write.getcomptype", "Wave_write.getcompname", "Wave_write.getparams", "Wave_write.tell", "Wave_write._needs_fact_chunk", "Wave_write.__enter__"]
    statement := "getnchannels, getsampwidth and getframerate give the attribute, or raise Error 'number of channels not set', 'sample width not set', 'frame rate not set' if it is 0. getnframes and tell give the number of frames written, not the one that was set; getformat the format; _needs_fact_chunk whether that is 3; __enter__ the object. getcomptype and getcompname give what setcomptype has stored, and AttributeError before that. getparams raises Error 'not all parameters set' if the channels, the width or the rate is 0, then AttributeError before setcomptype; else it gives channels, width, rate, the frames that were set, type and name. Nothing is changed."
    source := "Lib/wave.py:485-486, 501-504, 516-519, 529-532, 539-540, 559-566, 583-590, 640-641", status := .proven
    prop := ``Wv.WriteGet, thm := some ``Wv.writeGet_proven
    notes := wvScope ++ "Wrong functions: Wrong.lean getSet_wrong, has_wrong, wGetparams_wrong, wGives_wrong." },
  { id := "wv-write-file", pyFile := "Lib/wave.py", pyFns := ["Wave_write.initfp", "Wave_write.__init__", "Wave_write._write_header", "Wave_write._ensure_header_written", "Wave_write._patchheader", "Wave_write.writeframesraw", "Wave_write.writeframes", "Wave_write.close", "Wave_write.__exit__", "Wave_write.__del__"]
    statement := "initfp stores 0 for all numbers, PCM, and that there is no header. __init__ opens a path with mode 'wb', and closes it after an exception of initfp. _write_header: AssertionError if the header is there; write(b'RIFF'); if no frames were set, their number is initlength by the size of a frame, rounded down; tell, whose place is forgotten after AttributeError or OSError; one write of the size, 'WAVE' and the format; for floats 'fact', 4, tell, and the number of frames; 'data'; tell, if the first one gave a place; the size of the audio. struct.error for a number that does not fit its field, after what is already written. _ensure_header_written: nothing if the header is there, else Error '# channels not specified', 'sample width not specified', 'sampling rate not specified' for the first that is missing, else _write_header. _patchheader: AssertionError without a header; nothing if the header has the size of what was written; else tell, seek to the size of all and write it, for floats to the number of frames, then to the size of the audio, and seek back. writeframesraw: the bytes of data; the header; one write of all of them, each sample turned on a big-endian machine; then the bytes and the whole frames are counted, whatever write gives. writeframes: the same, then _patchheader if the sizes differ. close: if the file is true, the header, a byte 0 after an odd number of bytes, _patchheader if the sizes differ, flush; in any case _file is None afterwards, and a file that the object has opened is closed, once. __exit__ and __del__ do the same as close."
    source := "Lib/wave.py:456-483, 488-489, 592-624, 630-638, 643-690", status := .proven
    prop := ``Wv.WriteFile, thm := some ``Wv.writeFile_proven
    notes := wvScope ++ "Bytes-like data is a step that gives its bytes or raises. That initfp stores _file first is not told apart. The size of frames that were set can be negative or more than fits, and then struct.error comes. After close the methods raise AttributeError of None, as the statement of each says. Wrong functions: Wrong.lean writeInit_wrong, writeNew_wrong, writeHeader_wrong, ensureHeader_wrong, patchHeader_wrong, writeRaw_wrong, writeframes_wrong, writeClose_wrong." },
  { id := "wv-open", pyFile := "Lib/wave.py", pyFns := ["open"]
    statement := "open(f, mode) with a mode of None takes f.mode if f has one, else 'rb'. 'r' and 'rb' give Wave_read(f), 'w' and 'wb' Wave_write(f); any other mode, also one that is no str, is Error \"mode must be 'r', 'rb', 'w', or 'wb'\"."
    source := "Lib/wave.py:693-704", status := .proven
    prop := ``Wv.OpenOnly, thm := some ``Wv.openOnly_proven
    notes := wvScope ++ "A mode is a str or an object that is equal to none of the four. Wrong functions: Wrong.lean waveOpen_wrong." },
  { id := "wv-write-law", pyFile := "Lib/wave.py", pyFns := ["Wave_write.writeframesraw", "Wave_write.writeframes", "Wave_write.close", "Wave_write._write_header", "Wave_write._patchheader"]
    statement := "For a file that takes all bytes, parameters that fit their fields and audio whose size fits 32 bits with the header: with wave.open(f, 'wb') as w, then setparams and any number of writeframes and writeframesraw, leaves behind what was in the file exactly the header with the true size and number of whole frames, the audio, and a byte 0 if its size is odd, whatever number of frames was set. For a file whose tell and seek raise OSError the same is so for writeframesraw only, or for one write, if the first header (frames that were set, or those of the first write) has the true size; if it has not, for writeframesraw only, OSError comes out at the end, and the file keeps the first header, the audio and the padding."
    source := "Lib/wave.py:592-690; the RIFF format", status := .proven
    prop := ``Wv.WriteLaw, thm := some ``Wv.write_law
    notes := wvScope ++ "Mem.lean says the bytes of a file without the code (wavBytes). The size of the first header must fit too; wv-limit says what is if not. writeframes for a file that cannot seek, with more than one write, is not in the law." },
  { id := "wv-read-law", pyFile := "Lib/wave.py", pyFns := ["Wave_read.initfp", "Wave_read.setpos", "Wave_read.rewind", "Wave_read.readframes", "Wave_read.tell", "Wave_read.getparams", "Wave_read.getformat"]
    statement := "Of a file with the bytes of wv-write-law from its place on, whatever is before and behind it, Wave_read gives the parameters of the header, and any sequence of setpos, rewind, readframes and tell gives what the audio d says: setpos(p) goes to frame p if 0 <= p <= len(d) // size of a frame, else Error and nothing changes; readframes(n) gives the next n frames, or as many bytes as there are, all of them for a negative n; tell the number of the frame. For a file that cannot seek the same is so for readframes and tell."
    source := "Lib/wave.py:263-383; Doc/library/wave.rst", status := .proven
    prop := ``Wv.ReadLaw, thm := some ``Wv.read_law
    notes := wvScope ++ "An incomplete frame at the end is given, and not counted by tell, as ideal in Law.lean says." },
  { id := "wv-round-trip", pyFile := "Lib/wave.py", pyFns := ["Wave_read.getparams", "Wave_read.readframes", "Wave_write.writeframes", "Wave_write.writeframesraw", "Wave_write.close"]
    statement := "What Wave_write writes, in the cases in which wv-write-law gives the true header, Wave_read reads with the same channels, width, rate and format, with as many frames as whole ones were written, and readframes of that number gives them."
    source := "Lib/wave.py:226-690", status := .proven
    prop := ``Wv.RoundTrip, thm := some ``Wv.round_trip
    notes := wvScope ++ "The compression name is not kept: Wave_read always gives 'not compressed'. A frame at the end that is not whole is not read by this call." },
  { id := "wv-open-errors", pyFile := "Lib/wave.py", pyFns := ["Wave_read.__init__"]
    statement := "Whatever is in the file, an exception of wave.open(f, 'rb') for an open file f is wave.Error, EOFError without a text, RuntimeError without a text, or one that a step of the file has raised; of these none that is an AttributeError or OSError of tell, or an OSError of seek. So struct.error and ZeroDivisionError never come out, unless a step of the file raises them."
    source := "Lib/wave.py:118-305, 389-423", status := .proven
    prop := ``Wv.LeakLaw, thm := some ``Wv.leak_law
    notes := wvScope ++ "modelFuel, more than n passes, is among the outcomes of the model." },
  { id := "wv-limit", pyFile := "Lib/wave.py", pyFns := ["Wave_write._write_header", "Wave_write._ensure_header_written"]
    statement := "If the size for the first header does not fit into 32 bits, the call that would write it raises struct.error \"'L' format requires 0 <= number <= 4294967295\", the file has got RIFF and nothing else, and the object is still without a header, so that the next call, also the one of close, writes RIFF again."
    source := "Lib/wave.py:630-638, 643-660", status := .proven
    prop := ``Wv.LimitLaw, thm := some ``Wv.limit_law
    notes := wvScope ++ "For the file of wv-write-law. That close writes RIFF again follows from wv-write-file." },
  { id := "wv-params-free", pyFile := "Lib/wave.py", pyFns := ["Wave_write.setparams"]
    statement := "Parameters that setparams takes on a new object are taken on one that has other parameters and no audio yet."
    source := "Lib/wave.py:568-581; Doc/library/wave.rst setparams", status := .refuted
    prop := ``Wv.ParamsFree, thm := some ``Wv.paramsFree_refuted
    bug := some "wave-setparams-order"
    notes := wvScope ++ "After a width of 2, (1, 4, 8000, 0, 'NONE', 'x', 3) is refused, because setformat runs before setsampwidth. Known: python/cpython#160030." },
  { id := "wv-no-change-after-write", pyFile := "Lib/wave.py", pyFns := ["Wave_write.setnchannels"]
    statement := "After a call of writeframes or writeframesraw that has returned, setnchannels raises Error."
    source := "Doc/library/wave.rst:344-346; Lib/wave.py:494-499", status := .refuted
    prop := ``Wv.NoChangeAfterWrite, thm := some ``Wv.noChange_refuted
    bug := some "wave-set-after-empty-write"
    notes := wvScope ++ "After writeframes(b'') the header is written and the number of channels can still be changed. Known: python/cpython#158768, closed as not planned." },
  { id := "wv-getparams-error", pyFile := "Lib/wave.py", pyFns := ["Wave_write.getparams"]
    statement := "getparams raises nothing but wave.Error."
    source := "Lib/wave.py:583-587; Doc/library/wave.rst", status := .refuted
    prop := ``Wv.ParamsError, thm := some ``Wv.paramsError_refuted
    bug := some "wave-getparams-no-comptype"
    notes := wvScope ++ "AttributeError if channels, width and rate are set and setcomptype has not been called." },
  { id := "wv-only-wave-error", pyFile := "Lib/wave.py", pyFns := ["Wave_read.initfp", "_Chunk.seek", "_Chunk.skip"]
    statement := "wave.open of any bytes gives an object, or raises wave.Error or EOFError."
    source := "Doc/library/wave.rst:62-65; Lib/wave.py:263-292", status := .refuted
    prop := ``Wv.OnlyWaveError, thm := some ``Wv.onlyWaveError_refuted
    bug := some "wave-open-runtime-error"
    notes := wvScope ++ "A chunk that says it is larger than what is left of the RIFF chunk gives RuntimeError without a text." }
]
end PyLean.TextLibs
