import PyLean.Registry
import PyLean.TextLibs.Ta.NumWrong
import PyLean.TextLibs.Ta.FileWrong
import PyLean.TextLibs.Ta.StreamWrong
import PyLean.TextLibs.Ta.StreamGz
import PyLean.TextLibs.Ta.InfoWrong

/-! Registry entries of Lib/tarfile.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.Registry PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B)
open PyLean.TextLibs.Sh (Only Ret Err)
namespace Ta
def Fields : Prop := StnSpec stn ∧ NtsSpec nts ∧ NtiSpec nti ∧ ItnSpec itn ∧ ChksumSpec calcChksums
theorem fields_proven : Fields := ⟨stn_spec, nts_spec, nti_spec, itn_spec, chksum_spec⟩
def Copies : Prop := CopySpec copyfileobj ∧ SafeReadSpec safeRead ∧ PrintSpec safePrint
theorem copies_proven : Copies := ⟨copy_spec, safeRead_spec, print_spec⟩
def LowLevel : Prop := ∀ (U N : Type) (W : OsW U N), Only (LlInitIs W) (fun a => llInit W a.1 a.2) ∧ Only (fun (_ : Unit) => Fd W.close) (fun _ => llClose W) ∧ Only (fun n => Fd fun f => W.read f n) (llRead W) ∧ Only (LlWriteIs W) (llWrite W)
theorem lowLevel_proven : LowLevel := fun _ _ W => ⟨llInit_only W, llClose_only W, llRead_only W, llWrite_only W⟩
def Proxy : Prop := (∀ (U F : Type) (W : FW U F), Only (PxInitIs W) (pxInit W) ∧ Only (PxCallIs W) (pxCall W) ∧ Only (PxCloseIs W) (fun _ => pxClose W) ∧ ∀ s : Prox F × U, pxType s = (.ok (compType s.1.buf), s)) ∧ TypeSpec compType
theorem proxy_proven : Proxy := ⟨fun _ _ W => ⟨pxInit_only W, pxCall_only W, pxClose_only W, pxType_eq⟩, type_spec⟩
def InFile : Prop := (∀ F N : Type, InitSpec (F := F) (N := N) fifInit) ∧ ExSpec exInit ∧ ∀ (U F N : Type) (W : SW U F), Only (fun size s R => ReadIs (N := N) W size s (Ret R) (Err R)) (fifRead W) ∧
  Only (fun (b : B) s R => ReadIs (N := N) W (some b.length) s (fun d => Ret R ((d.length : Int), d ++ b.drop d.length)) (Err R)) (fifInto W) ∧ Only (SeekIs (U := U) (F := F) (N := N)) (fun a => fifSeek a.1 a.2) ∧
  SimpleSpec W (N := N) fifTell (fifSeekable W) fifClose fifFlush fifMode fifReadable fifWritable
theorem inFile_proven : InFile := ⟨fun _ _ => init_spec, ex_spec, fun _ _ _ W => ⟨read_only W, into_only W, seek_only, simple_spec W⟩⟩
def Errors : Prop := ErrSpec absPathErr specialErr absLinkErr outsideErr linkOutErr fallbackErr
theorem errors_proven : Errors := err_spec
def StreamBodies : Prop := ∀ (U F D N : Type) (W : StW U F D N), StreamSpec W (stInit W) (initReadGz W) (initWriteGz W) (stWrite W) (writeRaw W) (stClose W) (stDel W) stTell (stSeek W) (stRead W) (readIn W) (readRaw W)
theorem streamBodies_proven : StreamBodies := fun _ _ _ _ W => stream_spec W
def NumberBack : Prop := NumberLaw itn nti
theorem numberBack_proven : NumberBack := number_law
def FieldFree : Prop := FieldLaw calcChksums
theorem fieldFree_proven : FieldFree := field_law
def CopyBack : Prop := CopyLaw copyfileobj ∧ SafeReadLaw safeRead
theorem copyBack_proven : CopyBack := ⟨copy_law, safeRead_law⟩
def InFileIsMem : Prop := InFileLaw fifInit step
theorem inFileIsMem_proven : InFileIsMem := inFile_law
def StreamReads : Prop := StreamReadLaw stInit sstep
theorem streamReads_proven : StreamReads := stream_read_law
def StreamWrites : Prop := StreamWriteLaw stInit stWrite stClose
theorem streamWrites_proven : StreamWrites := stream_write_law
def Filters : Prop := (∀ (U F : Type) (W : PathW U F), Only (fun (a : TI F × T × Bool) s R => AttrsIs W a.1 a.2.1 a.2.2 s (Ret R) (Err R)) (fun a => filteredAttrs W a.1 a.2.1 a.2.2) ∧ Only (FilterIs W false) (fun a => tarFilter W a.1 a.2) ∧ Only (FilterIs W true) (fun a => dataFilter W a.1 a.2)) ∧ TrustedSpec fullyTrusted
theorem filters_proven : Filters := ⟨fun _ _ W => ⟨attrs_only W, filter_only W false, filter_only W true⟩, trusted_spec⟩
def FilterKeeps : Prop := KeepsLaw tarFilter dataFilter
theorem filterKeeps_proven : FilterKeeps := keeps_law
def FilterTwice : Prop := TwiceLaw tarFilter ∧ TwiceLaw dataFilter
theorem filterTwice_proven : FilterTwice := ⟨twice false, twice true⟩
def InfoSmall : Prop := InfoInitSpec tiInit ∧ TypesSpec isreg isfile isdir issym islnk ischr isblk isfifo issparse isdev ∧ BlockSpec block ∧ PathSpec getPath setPath getLinkpath setLinkpath ∧ ReprSpec tiRepr ∧
  ∀ (U F : Type), (∀ warn : String → String → Int → M U Unit, Only (GetTarfileIs (F := F) warn) (fun _ => getTarfile warn) ∧ Only (SetTarfileIs (F := F) warn) (setTarfile warn)) ∧ ∀ copy : Bool → TI F → M U (TI F), Only (ReplaceIs copy) fun a => tiReplace copy a.1 a.2.1 a.2.2
theorem infoSmall_proven : InfoSmall := ⟨infoInit_spec, types_spec, block_spec, path_spec, repr_spec, fun _ _ => ⟨fun w => ⟨getTarfile_only w, setTarfile_only w⟩, replace_only⟩⟩
end Ta

private def taScope : String := "Python source, tested on CPython 3.15.2 by difftest/textlibs_tar.py. Files, os, print, shutil, the clock, imports and the objects of the compression modules are steps that may give any value of their type or raise. Exceptions are the class and the text; __cause__ and __context__ are not modelled. "

def taEntries : List Entry := [
  { id := "tar-fields", pyFile := "Lib/tarfile.py", pyFns := ["stn", "nts", "nti", "itn", "calc_chksums"]
    statement := "stn: None is the ValueError 'metadata cannot contain None'; else the text encoded, cut to the length or filled with bytes 0 up to it; no 0 follows a text that is as long. nts: the bytes before the first 0, or all, decoded. An exception of the codec goes on. nti: an empty field is an IndexError. A field that begins with 0x80 is the bytes behind it, the highest first; with 0xff the same less 256 to the power of their number. Any other is the text before the first 0: a byte over 127 is InvalidHeaderError 'invalid header'; without the white space at its ends it is 0 if nothing is left, else what int(_, 8) reads: a sign, 0o or 0O, digits with single _ between them; what that refuses is the same InvalidHeaderError. itn, for two digits or more: the whole part of the number, if it is from 0 to 8**(digits-1)-1, as digits-1 octal digits and a byte 0, in every format; else, for GNU_FORMAT and from -256**(digits-1) to 256**(digits-1)-1, 0x80 or for a negative number 0xff, and digits-1 bytes of the number modulo 256**(digits-1), the highest first; any other is the ValueError 'overflow in number field'; None, a NaN and an infinity are the exceptions of int(). calc_chksums: 256 and the sum of the first 512 bytes without the eight from 148 on, and the same with each byte from 128 on less 256; fewer than 512 bytes are a struct.error."
    source := "Lib/tarfile.py:156-232", status := .proven
    prop := ``Ta.Fields, thm := some ``Ta.fields_proven
    notes := taScope ++ "The codec is any function that gives a value or raises; the difftest runs utf-8 and ascii. itn with fewer than two digits, which no caller uses, is not in the statement. Numbers are int, float or None. nti takes bytes. Wrong functions: stn_wrong, nts_wrong, nti_wrong, itn_wrong, chksum_wrong (NumWrong.lean)." },
  { id := "tar-number-back", pyFile := "Lib/tarfile.py", pyFns := ["itn", "nti"]
    statement := "For every int, every field of two bytes or more and every format: a number from 0 to 8**(digits-1)-1, or with GNU_FORMAT from -256**(digits-1) to 256**(digits-1)-1, is written in exactly that many bytes, and nti reads the same number; every other number is the ValueError 'overflow in number field'."
    source := "Lib/tarfile.py:172-219", status := .proven
    prop := ``Ta.NumberBack, thm := some ``Ta.numberBack_proven
    notes := taScope ++ "The ranges are those that the comment at 173-177 and 193-201 names. Direct test: textlibs_laws.py --law tar-number. Wrong functions: number_wrong (NumWrong.lean)." },
  { id := "tar-checksum-free", pyFile := "Lib/tarfile.py", pyFns := ["calc_chksums"]
    statement := "The two checksums of a header do not depend on the eight bytes of the checksum field: for all 148 bytes before, all 356 behind, and any two fields of eight bytes they are the same."
    source := "Lib/tarfile.py:221-232", status := .proven
    prop := ``Ta.FieldFree, thm := some ``Ta.fieldFree_proven
    notes := taScope ++ "Direct test: textlibs_laws.py --law tar-field. Wrong function: field_wrong (NumWrong.lean)." },
  { id := "tar-copies", pyFile := "Lib/tarfile.py", pyFns := ["copyfileobj", "_safe_read", "_safe_print"]
    statement := "copyfileobj: a bufsize None or 0 is 16384. Length 0 does nothing. Length None is one call of shutil.copyfileobj with the two files and the bufsize. Else as many blocks as go into the length and one of the rest, if there is one: each is one read of its size and one write of all that was read, before the next read; fewer bytes than the size are the given exception with 'unexpected end of data', and nothing of that block is written. _safe_read: a size up to 2**20, also a negative one, is one read. For more, reads of what is missing but at most 2**20, until all is there or a read is empty; the result is all of it joined. _safe_print: sys.stdout.encoding is asked once; without one the text is printed as it is, else encoded with it and backslashreplace and decoded with it; the end is a space."
    source := "Lib/tarfile.py:234-257, 266-289", status := .proven
    prop := ``Ta.Copies, thm := some ``Ta.copies_proven
    notes := taScope ++ "The encoding is None when stdout has no such attribute, as getattr with a default gives it. A negative bufsize is in the statement (divmod rounds down). The loop of _safe_read has as many passes as the size, and one. Wrong functions: copy_wrong, safeRead_wrong, print_wrong (NumWrong.lean)." },
  { id := "tar-copy-back", pyFile := "Lib/tarfile.py", pyFns := ["copyfileobj", "_safe_read"]
    statement := "Between two files in memory, for every bufsize from 0 on or None: without a length all that is left is copied; with a length n of which that many bytes are there, exactly the next n are, and the source stands behind them; with fewer it is the exception, the source is at its end, and a first part of the bytes was written. _safe_read gives the bytes that one read of the size gives and leaves the file at the same place, for every size, also with a file that refuses to read more than 2**20 bytes at once."
    source := "Lib/tarfile.py:234-257, 266-283", status := .proven
    prop := ``Ta.CopyBack, thm := some ``Ta.copyBack_proven
    notes := taScope ++ "A file in memory gives what it is asked for as far as it is there. Direct tests: textlibs_laws.py --law tar-copy, tar-safe-read. Wrong functions: copyLaw_wrong, the last of safeRead_wrong (NumWrong.lean)." },
  { id := "tar-low-level", pyFile := "Lib/tarfile.py", pyFns := ["_LowLevelFile.__init__", "_LowLevelFile.close", "_LowLevelFile.read", "_LowLevelFile.write"]
    statement := "__init__: mode 'r' opens with O_RDONLY, 'w' with O_WRONLY, O_CREAT and O_TRUNC, both with O_BINARY where os has it, and with 0o666; any other mode is the KeyError with it before anything is opened. The number of the file is the only attribute, and is not set if os.open raises. close, read and write are one call of os with the number; without the number they are the AttributeError and no call. read gives what os.read gives. write gives None: how many bytes os.write has written is dropped, also if it is less than all."
    source := "Lib/tarfile.py:335-351", status := .proven
    prop := ``Ta.LowLevel, thm := some ``Ta.lowLevel_proven
    notes := taScope ++ "Wrong functions: llInit_wrong, ll_wrong (FileWrong.lean)." },
  { id := "tar-proxy", pyFile := "Lib/tarfile.py", pyFns := ["_StreamProxy.__init__", "_StreamProxy.read", "_StreamProxy.getcomptype", "_StreamProxy.close"]
    statement := "__init__ keeps the file and one read of 512 bytes from it. The first read gives these bytes, all of them whatever the size is, and from then on read of the object is the method of the file. close closes the file. getcomptype looks only at the kept bytes: 1f 8b 08 is 'gz'; BZh, any byte, and 1AY&SY is 'bz2'; 5d 00 00 80 or fd 37 7a 58 5a is 'xz'; 28 b5 2f fd is 'zst'; anything else, fewer bytes too, is 'tar'."
    source := "Lib/tarfile.py:635-656", status := .proven
    prop := ``Ta.Proxy, thm := some ``Ta.proxy_proven
    notes := taScope ++ "If the first read of the file gives fewer bytes than the mark has, the type is 'tar': the code reads once. Wrong functions: proxy_wrong, type_wrong (FileWrong.lean)." },
  { id := "tar-in-file", pyFile := "Lib/tarfile.py", pyFns := ["_FileInFile.__init__", "_FileInFile.flush", "_FileInFile.mode", "_FileInFile.readable", "_FileInFile.writable", "_FileInFile.seekable", "_FileInFile.tell", "_FileInFile.seek", "_FileInFile.read", "_FileInFile.readinto", "_FileInFile.close", "ExFileObject.__init__"]
    statement := "__init__ keeps file, offset, size and name; position 0, not closed, map_index 0; the map has for each block of blockinfo, or for one with all data if that is None, a hole before it if it begins behind the end of the block before, and the block with its place in the archive, which is the offset and the lengths of all blocks before; then a hole up to the size. read: the size is what is left up to the end, or the argument if that is less. As long as some is missing: a map without blocks is an IndexError; the block with the position is looked for from map_index on, around the end; of a block with data one seek and one read of the file take what is asked for and is in the block, and any other number of bytes is a ReadError 'unexpected end of data'; a hole gives bytes 0. A negative size gives nothing. readinto reads the length of the buffer, puts the bytes at its start and gives their number. seek: from the start, the position or the end, for 0, 1, 2, cut to 0 and the size; it gives the new position; another whence is the ValueError 'Invalid argument' with no change. tell gives the position; seekable asks the file; close only sets closed. flush gives None, mode 'rb', readable True and writable False, whatever the object is, and change nothing (constant bodies). ExFileObject.__init__ makes a _FileInFile of the file of the TarFile and of offset_data, size, name and sparse of the member, and gives it to io.BufferedReader.__init__."
    source := "Lib/tarfile.py:668-775", status := .proven
    prop := ``Ta.InFile, thm := some ``Ta.inFile_proven
    notes := taScope ++ "The loop that looks for the block has no end if no block has the position; the model then has no outcome (modelFuel). tar-in-file-mem shows that this cannot be for blocks in order. blockinfo is a list of pairs of ints. Wrong functions: init_wrong, read_wrong, into_wrong, seek_wrong, simple_wrong, ex_wrong (FileWrong.lean)." },
  { id := "tar-in-file-mem", pyFile := "Lib/tarfile.py", pyFns := ["_FileInFile.__init__", "_FileInFile.tell", "_FileInFile.seek", "_FileInFile.read", "_FileInFile.readinto"]
    statement := "For every archive in memory, every member whose blocks are in order, do not overlap, end within its size and have their data in the archive (or with no list of blocks), and every sequence of read (None or any number), readinto, seek (any place, any whence) and tell, with the file of the archive moved to any place in between: the results are those of a file in memory with the data of the member, where each place in no block is a byte 0. It differs from io.BytesIO in two points, which the statement has: seek stops at 0 and at the size, and read of a negative number gives nothing instead of everything. So read always ends and never raises there."
    source := "Lib/tarfile.py:668-764", status := .proven
    prop := ``Ta.InFileIsMem, thm := some ``Ta.inFileIsMem_proven
    notes := taScope ++ "The file of the archive gives what it is asked for as far as it is there. Direct test: textlibs_laws.py --law tar-infile. Wrong functions: inFile_wrong (FileWrong.lean)." },
  { id := "tar-filter-errors", pyFile := "Lib/tarfile.py", pyFns := ["AbsolutePathError.__init__", "OutsideDestinationError.__init__", "SpecialFileError.__init__", "AbsoluteLinkError.__init__", "LinkOutsideDestinationError.__init__", "LinkFallbackError.__init__"]
    statement := "Each sets tarinfo to the member, the three with a path also _path, and has one argument, the text, with the repr of the name of the member and of the path: 'member N has an absolute path'; 'N would be extracted to P, which is outside the destination'; 'N is a special file'; 'N is a link to an absolute path'; 'N would link to P, which is outside the destination'; 'link N would be extracted as a copy of P, which was rejected'."
    source := "Lib/tarfile.py:786-820", status := .proven
    prop := ``Ta.Errors, thm := some ``Ta.errors_proven
    notes := taScope ++ "Name and path are str. Wrong functions: err_wrong, three for each (FileWrong.lean)." },
  { id := "tar-stream", pyFile := "Lib/tarfile.py", pyFns := ["_Stream.__init__", "_Stream.__del__", "_Stream._init_write_gz", "_Stream.write", "_Stream.__write", "_Stream.close", "_Stream._init_read_gz", "_Stream.tell", "_Stream.seek", "_Stream.read", "_Stream._read", "_Stream.__read"]
    statement := "All attributes are in each result, and one that is not set is the AttributeError with its name. __init__: without a file a _LowLevelFile of name and mode is opened and is the object's own; '*' puts a _StreamProxy before the file and takes its type; name is os.fspath of the name, '' for None; mode, comptype, fileobj, bufsize, buf b'', pos 0 and closed False are set. Then for 'gz' zlib is imported, crc is that of nothing, and the header is read or written; for 'bz2', 'xz' and 'zst' the module is imported and an object made, to write with compresslevel, with preset, and with nothing; 'tar' needs nothing; any other type is a CompressionError with its repr. An ImportError becomes a CompressionError 'M module is not available'. Any exception there closes the file that was opened here, then sets closed, and goes on. _init_write_gz: a raw compressor of the level; the clock only if mtime is None; a time from 0 to below 2**32 without its fraction, any other as 0; 1f 8b 08 08, the time in four bytes, 02 ff; a name without .gz at the end and then without its directories is kept and written in Latin-1 with ? for other characters, and a byte 0. _init_read_gz: other bytes than 1f 8b are a ReadError 'not a gzip file', a method other than 8 a CompressionError; then the extra field, the name, the comment and the two bytes of a checksum are read as the flags say; an end of the file is only seen, as a TypeError of ord, at the flags and the length of the extra field. write: for 'gz' the checksum goes on over the bytes; pos goes on by their number; what the compressor gives, or for 'tar' the bytes, goes to __write: it waits in buf, and as long as more than bufsize bytes wait, one write of the file takes that many. close: nothing if closed; else closed is set first; to write, the rest of the compressor goes to what waits, and if bytes wait then they are one write, with two more of the checksum and pos modulo 2**32 for 'gz'; an own file is closed also if something of this raises. __del__: close, if closed is there and not true. tell gives pos. seek: back is a StreamError; else reads of bufsize until the place or an empty one, and a read of the rest; it gives pos. read: None is an AssertionError; else _read, and pos goes on. _read: 'tar' is __read; else passes until there are enough bytes or no more input: the bytes that wait, or a block of the file, go to the decompressor with the number that is missing; for 'gz' its unconsumed_tail waits; the others get a block only if they need input; an exception of the class in exception is a ReadError 'invalid compressed data'. __read: blocks of bufsize until there are enough bytes or none come; what is too much waits."
    source := "Lib/tarfile.py:365-627", status := .proven
    prop := ``Ta.StreamBodies, thm := some ``Ta.streamBodies_proven
    notes := taScope ++ "The compressors are objects whose methods give anything; in the difftest one object has the methods of both kinds, so that write on a stream to read is a step and not the AttributeError. The difftest replaces all modules, bz2 too. Opening a _LowLevelFile is one step here (tar-low-level); the proxy is that of tar-proxy. The name is a str. Loops have fuel: with a bufsize of 0 or less __write may never end, which is no outcome. The assertion of read is off under -O. In 3.15.2 the loop of _read (586-609) goes on to use a decompressor for xz, bz2 or zst after its end if the file has more bytes, which is an EOFError: gh-159643, known and fixed later. For 'gz' the bytes behind the end of the first member of a gzip file go to the same object, which gives nothing for them (586-611). Wrong functions: twelve theorems in StreamWrong.lean." },
  { id := "tar-stream-read", pyFile := "Lib/tarfile.py", pyFns := ["_Stream.__init__", "_Stream.read", "_Stream._read", "_Stream.__read", "_Stream.seek", "_Stream.tell"]
    statement := "Without compression (comptype 'tar'), for all bytes of the file, every bufsize from 1 on, all numbers of bytes that each read of the file gives (at least one before the end and at most what was asked for), and every sequence of read (0 or more bytes), seek and tell: the results are those of the bytes in memory; seek stops at the end, and to go back is the StreamError."
    source := "Lib/tarfile.py:365-441, 541-627", status := .proven
    prop := ``Ta.StreamReads, thm := some ``Ta.streamReads_proven
    notes := taScope ++ "The file is given by the caller. Direct test: textlibs_laws.py --law tar-stream-read. Wrong functions: streamRead_wrong (FileWrong.lean). For gzip see tar-stream-gz." },
  { id := "tar-stream-write", pyFile := "Lib/tarfile.py", pyFns := ["_Stream.__init__", "_Stream.write", "_Stream.__write", "_Stream.close"]
    statement := "Without compression, for every bufsize from 1 on and every list of bytes that are written and then close: the writes of the file, joined, are these bytes in order; each but the last has bufsize bytes, the last has 1 to bufsize; with no bytes there is no write; pos is the number of bytes."
    source := "Lib/tarfile.py:365-441, 470-509", status := .proven
    prop := ``Ta.StreamWrites, thm := some ``Ta.streamWrites_proven
    notes := taScope ++ "The file is given by the caller and takes every write. Direct test: textlibs_laws.py --law tar-stream-write. Wrong functions: streamWrite_wrong (FileWrong.lean)." },
  { id := "tar-stream-gz", pyFile := "Lib/tarfile.py", pyFns := []
    statement := "The same as tar-stream-read for comptype 'gz': the file has a gzip header without flags, a raw deflate stream of the data, and at least one byte more. Assumed of the inflater (Inflates): it uses a first part of the bytes that it gets and gives the others back as its tail, gives the data in order and never more than the limit, uses at least one byte or gives at least one, and uses bytes behind the stream only when all data have been given."
    source := "Lib/tarfile.py:365-441, 511-627", status := .open
    prop := ``Ta.StreamGzLaw, thm := none
    notes := taScope ++ "Only tested, statement and assumption, on the real zlib with short reads, small blocks, limits from 1 on, and long matches: textlibs_laws.py --law tar-stream-gz. The proof would be the invariant of tar-stream-read with the state of the inflater." },
  { id := "tar-filters", pyFile := "Lib/tarfile.py", pyFns := ["_get_filtered_attrs", "fully_trusted_filter", "tar_filter", "data_filter"]
    statement := "_get_filtered_attrs, in this order: the real path of the destination; the name without '/' and os.sep at its start; if that is absolute an AbsolutePathError; if one of its parts is '..', normpath of it; the real path of the destination joined with the name; if commonpath of that and the destination is not the destination an OutsideDestinationError with that path; for a hard or symbolic link whose name is '.' after normpath the same error; the permissions. None stays None. For tar_filter they are the bits of 0o755 that are set. For data_filter: a file or a hard link gets read and write for the owner, x for each who has it but only if the owner has it, r for group and others who have it, and nothing else; a directory or a symbolic link gets None; any other type is a SpecialFileError. Then, for data_filter, uid, gid, uname and gname get None, and for a link: an absolute linkname is an AbsoluteLinkError; normpath of it is the new one; the real path of the destination joined with the directory of the name (without separators at its end; only for a symbolic link) and the new linkname must be inside, as before, else a LinkOutsideDestinationError with that path. realpath is asked with ALLOW_MISSING. The dictionary has only the attributes that change, in the order name, mode, uid, gid, uname, gname, linkname; a name that began with a separator is always in it. An exception of a function of os.path goes on. tar_filter and data_filter give the member itself if the dictionary is empty, else member.replace of it with deep=False. fully_trusted_filter gives the member itself, looks at nothing and changes nothing (constant body)."
    source := "Lib/tarfile.py:827-922", status := .proven
    prop := ``Ta.Filters, thm := some ``Ta.filters_proven
    notes := taScope ++ "Tested by difftest/textlibs_tarinfo.py with os.path of POSIX and of Windows. The functions of os.path, os.sep and copy.copy are outside and may give anything; path and the tests of the type are those of the class (tar-info-small), not of a subclass. name and linkname are str, the permissions an int or None. The order of the dictionary is only tested. Wrong functions: attrs_wrong, trusted_wrong, tar_wrong, data_wrong (InfoWrong.lean)." },
  { id := "tar-filter-keeps", pyFile := "Lib/tarfile.py", pyFns := ["_get_filtered_attrs", "tar_filter", "data_filter"]
    statement := "Whatever the functions of os.path give, and with a copy.copy that gives the same attributes: a member from tar_filter has all attributes of the first but name and mode, and mode is the bits of 0o755 of the old one, or None; a member from data_filter has all but name, mode, linkname, uid, gid, uname and gname; the last four are None; linkname has only changed for a link; the type is a regular file, a link or a directory, or mode was None; mode is as tar-filters says. If it is the same object, no attribute has changed."
    source := "Lib/tarfile.py:827-922", status := .proven
    prop := ``Ta.FilterKeeps, thm := some ``Ta.filterKeeps_proven
    notes := taScope ++ "These are the attributes that Doc/library/tarfile.rst names for the two filters, but one: with mode None the filter does not refuse a special file (859, 875-877), as the statement says. Direct test: textlibs_laws.py --law tar-filter-keeps. Wrong functions: keeps_wrong (InfoWrong.lean)." },
  { id := "tar-filter-twice", pyFile := "Lib/tarfile.py", pyFns := ["_get_filtered_attrs", "tar_filter", "data_filter"]
    statement := "If tar_filter or data_filter gives a member, the same filter with the same destination gives that member itself, with no change. Assumed: os.sep is '/'; the functions of os.path always give the same for the same argument (the file system does not change); a path is absolute if and only if it begins with '/'; normpath of its own result is that result, and it leaves a path absolute or not absolute; copy.copy gives the same attributes."
    source := "Lib/tarfile.py:827-922", status := .proven
    prop := ``Ta.FilterTwice, thm := some ``Ta.filterTwice_proven
    notes := taScope ++ "Nothing is assumed of realpath, join, dirname and commonpath but that they are functions. Direct test, also of what is assumed of normpath: textlibs_laws.py --law tar-filter-twice. Wrong functions: twice_wrong (InfoWrong.lean)." },
  { id := "tar-info-small", pyFile := "Lib/tarfile.py", pyFns := ["TarInfo.__init__", "TarInfo.tarfile", "TarInfo.path", "TarInfo.linkpath", "TarInfo.__repr__", "TarInfo.replace", "TarInfo._block", "TarInfo.isreg", "TarInfo.isfile", "TarInfo.isdir", "TarInfo.issym", "TarInfo.islnk", "TarInfo.ischr", "TarInfo.isblk", "TarInfo.isfifo", "TarInfo.issparse", "TarInfo.isdev"]
    statement := "__init__ sets name to the argument, mode 0o644, type b'0', linkname, uname and gname '', sparse None, pax_headers {}, and the other numbers 0; _tarfile, _sparse_structs and _link_target are not set (constant body). tarfile, to read and to set, first warns with its text, DeprecationWarning and stacklevel 2; if that raises, nothing else happens; then it gives _tarfile, or the AttributeError if that is not set, or sets it. path is name and linkpath is linkname, to read and to set, and no other attribute changes. __repr__ is '<C N at 0xI>' with the name of the class, the repr of the name, and id(self) in base 16. replace makes one copy, deepcopy or, for deep=False, copy, and sets the attributes that are given, also to None; the others are those of the copy; self does not change. _block: a negative number is InvalidHeaderError 'invalid offset'; else the least multiple of 512 that is not below it. isreg and isfile: type is b'0', a byte 0, b'7' or b'S'; isdir b'5'; issym b'2'; islnk b'1'; ischr b'3'; isblk b'4'; isfifo b'6'; isdev one of the last three; issparse: sparse is not None, an empty list too."
    source := "Lib/tarfile.py:979-1068, 1736-1785", status := .proven
    prop := ``Ta.InfoSmall, thm := some ``Ta.infoSmall_proven
    notes := taScope ++ "Tested by difftest/textlibs_tarinfo.py. The attributes have the types that the module gives them; mode, uid, gid, mtime, uname and gname may be None. Which objects a copy shares with self is copy's: the statement has the one call. import warnings is not a step. Wrong functions: infoInit_wrong, tarfile_wrong, path_wrong, repr_wrong, replace_wrong, block_wrong, types_wrong (InfoWrong.lean)." }]
end PyLean.TextLibs
