import PyLean.Registry
import PyLean.TextLibs.Zf.RecWrong
import PyLean.TextLibs.Zf.StreamWrong

/-! Registry entries of the records of Lib/zipfile/__init__.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.Registry PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
namespace Zf
def Extras : Prop := ExtraSpec mkExtra extraInit ∧ ReadOneSpec readOne ∧ SplitSpec split ∧ StripSpec strip
theorem extras_proven : Extras := ⟨extraSpec_proven, readOne_proven, split_proven, strip_proven⟩
def Records : Prop := EndOfSpec endOf ∧ RfindSpec (fun sig d => rfindAt sig 0 d) ∧ ∀ (U : Type) (W : Fp U), Only (End64Steps W) (fun a => endRec64 W a.1 a.2) ∧ Only (RecSteps W) (fun _ => endRecData W)
theorem records_proven : Records := ⟨endOf_proven, rfind_proven, fun _ W => ⟨end64_only W, rec_only W⟩⟩
def Checks : Prop := ∀ (U : Type) (print : T → List Int → M U Unit), Only (PrepSteps print) (fun a => handlePrepended print a.1 a.2) ∧ (∀ W : Fp U, Only (CheckSteps W) fun _ => checkZip print W) ∧ ∀ W : ZipArg U, Only (IsSteps print W) fun _ => isZipfile print W
theorem checks_proven : Checks := fun _ p => ⟨prep_only p, check_only p, is_only p⟩
def Found : Prop := FoundLaw endRecData ∧ Found64Law endRecData
theorem found_proven : Found := ⟨found_law, found64_law⟩
def Position : Prop := PositionLaw (isZipfile fun _ _ => pure ())
theorem position_not : ¬Position := position_refuted
def Root : Prop := RootLaw fromFile
theorem root_not : ¬Root := root_refuted
def Infos : Prop := SanitizeSpec sanitize ∧ IsDirSpec isDir ∧ ReprSpec reprInfo ∧ ∀ U : Type, InitSpec (U := U) initInfo ∧ LevelSpec (U := U) getLevel setLevel
theorem infos_proven : Infos := ⟨sanitize_proven, isDir_proven, repr_proven, fun _ => ⟨init_proven, level_proven⟩⟩
def Headers : Prop := EncodeSpec encodeName ∧ ∀ U : Type, HeaderSpec (U := U) fileHeader
theorem headers_proven : Headers := ⟨encode_proven, fun _ => header_proven⟩
def HeaderLaws : Prop := NameLaw encodeName ∧ DateLaw dosStamp
theorem headerLaws_proven : HeaderLaws := ⟨name_law, date_law⟩
def Decodes : Prop := ∀ U : Type, Zip64Spec (U := U) zip64Field ∧ PathSpec (U := U) pathField ∧ DecodeSpec (U := U) decodeExtra
theorem decodes_proven : Decodes := fun _ => ⟨zip64_proven, path_proven, decode_proven⟩
def Makers : Prop := ClampSpec clampDate ∧ DropSpec dropSeps ∧ ∀ (U P Mt : Type), (∀ (o : Os) (W : FromW U P Mt), Only (FromSteps o W) fun a => fromFile o W a.1 a.2.1 a.2.2) ∧ ∀ W : DateW U Mt, Only (ForSteps W) fun a => forArchive W a.1 a.2
theorem makers_proven : Makers := ⟨clamp_proven, dropSeps_proven, fun _ _ _ => ⟨from_only, for_only⟩⟩
def Decrypts : Prop := GenCrcSpec genCrc ∧ TableLaw crcByte ∧ DecrypterSpec newDecrypter decrypt
theorem decrypts_proven : Decrypts := ⟨genCrc_proven, table_law, decrypter_proven⟩
def Methods : Prop := CheckCompSpec checkCompression ∧ ∀ U O : Type, CompressorSpec (U := U) (O := O) getCompressor ∧ DecompressorSpec (U := U) (O := O) getDecompressor
theorem methods_proven : Methods := ⟨checkComp_proven, fun _ _ => ⟨compressor_proven, decompressor_proven⟩⟩
def Lzmas : Prop := ∀ (U O L : Type) (W : Lzma U O L), LzInitSpec (U := U) (O := O) lzInit ∧ Only (StartSteps W) (fun _ => lzStart W) ∧ (∀ d, Only (OutSteps W fun o => W.compress o d) fun _ => lzCompress W d) ∧ Only (OutSteps W W.flush) (fun _ => lzFlush W) ∧
  DecInitSpec (U := U) (O := O) decInit ∧ NeedsSpec W (decNeeds W) ∧ Only (DecSteps W) fun a => decDecompress W a.1 a.2
theorem lzmas_proven : Lzmas := fun _ _ _ W => ⟨lzInit_proven, start_only W, compress_only W, flush_only W, decInit_proven, needs_proven W, dec_only W⟩
def Crypts : Prop := CryptLaw newDecrypter decrypt
theorem crypt_law_entry : Crypts := crypt_law
def LzmaPieces : Prop := LzmaLaw lzCompress lzFlush fun W d => decDecompress W d (-1)
theorem lzma_law_entry : LzmaPieces := lzma_law
def Shareds : Prop := ∀ U : Type, (∀ look : M U Unit, ShInitSpec look (shInit look)) ∧ ShTellSpec (U := U) shTell ∧ ∀ W : ShW U, Only (ShSeekSteps W) (fun a => shSeek W a.1 a.2) ∧ Only (ShReadSteps W) (shRead W) ∧ ShCloseSpec W (shClose W)
theorem shareds_proven : Shareds := fun _ => ⟨shInit_proven, shTell_proven, fun W => ⟨shSeek_only W, shRead_only W, shClose_proven W⟩⟩
def Alone : Prop := SharedLaw shRead shSeek
theorem shared_law_entry : Alone := shared_law
def Tellables : Prop := ∀ U : Type, TellableSpec (U := U) tlInit tlWrite tlTell tlFlush tlClose
theorem tellables_proven : Tellables := fun _ => tellable_proven
def ExtObject : Prop := ∀ (U O : Type) (W : ExtW U O), Only (InitDecSteps W) (fun _ => initDecrypter W) ∧ Only (PwdSteps W) (fun a => initPwd W a.1 a.2) ∧ Only (ExtInitSteps W) (fun a => extInit W a.1 a.2.1 a.2.2.1 a.2.2.2) ∧ ExtReprSpec (O := O) extRepr ∧
  AskSpec (U := U) (O := O) readable isSeekable ∧ ExtCloseSpec W (extClose W)
theorem extObject_proven : ExtObject := fun _ _ W => ⟨initDec_only W, pwd_only W, extInit_only W, extRepr_proven, ask_proven, extClose_proven W⟩
def ExtStep : Prop := ∀ (U O : Type) (W : ExtW U O), Only (Read2Steps W) (read2 W) ∧ Only (FeedSteps W) (feed W) ∧ (W.isType (noAttr "decompress") = false → Only (InflateSteps W) fun a => inflate W a.1 a.2) ∧ UpdateSpec W (updateCrc W) ∧ Only (StepSteps W) (readStep W)
theorem extStep_proven : ExtStep := fun _ _ W => ⟨read2_only W, feed_only W, inflate_only W, update_proven W, step_only W⟩
def ExtReads : Prop := ∀ (U O : Type) (W : ExtW U O), ExtReadSpec W (extRead W) ∧ ReadSpec W true (extRead1 W) ∧ (∀ fuel, Only (PeekSteps W fuel) (extPeek W fuel)) ∧ ∀ line : Int → X U O Wv.B, ReadlineSpec line (extReadline line)
theorem extReads_proven : ExtReads := fun _ _ W => ⟨extRead_proven W, body_proven W true, peek_only W, readline_proven⟩
def ExtMoves : Prop := ∀ (U O : Type) (W : ExtW U O), TellSpec (U := U) (O := O) extTell ∧ Only (RewindSteps W) (fun a => rewind W a.1 a.2.1 a.2.2) ∧ (∀ fuel k n, (parts n).length < k → skip W fuel k n = skipAll W fuel (parts n)) ∧ ∀ fuel, Only (SeekSteps W fuel) fun a => extSeek W fuel a.1 a.2
theorem extMoves_proven : ExtMoves := fun _ _ W => ⟨tell_proven, rewind_only W, skip_parts W, seek_only W⟩
def Streams : Prop := StreamLaw extM
theorem stream_law_entry : Streams := stream_law
def Writers : Prop := ∀ U O : Type, WrAsksSpec (U := U) (O := O) wrFile wrName wrMode wrWritable ∧ ∀ W : WrW U O, Only (WrInitSteps W) (wrInit W) ∧ Only (WrWriteSteps W) (wrWrite W) ∧ Only (WrCloseSteps W) fun _ => wrClose W
theorem writers_proven : Writers := fun _ _ => ⟨wrAsks_proven, fun W => ⟨wrInit_only W, wrWrite_only W, wrClose_only W⟩⟩
end Zf

def zfScope : String := "TextLibs/Zf mirrors the file. Bytes are lists of numbers under 256, a text is a list of code points, struct is modelled with its exceptions. The file object, time, os, warnings and the compressors are steps: each gives any value of its type or any exception and may change everything outside. Difftest: difftest/textlibs_zipfile.py. "

def zfEntries : List Entry := [
  { id := "zf-extra", pyFile := "Lib/zipfile/__init__.py", pyFns := ["_Extra.__new__", "_Extra.__init__", "_Extra.read_one", "_Extra.split", "_Extra.strip"]
    statement := "_Extra(val, id) has the bytes val and the id; __init__ on an object that exists changes only the id. read_one gives fewer than four bytes as an item without an id and nothing left; else the id is the first two bytes and the length the next two, lowest first, the item is these four and as many of the next bytes as the length says and are there, and the rest is what follows. For any fields one after another, split gives each with its id, and then what is left if that is not empty: fewer than four bytes without an id, or a field that is cut short with its id. strip leaves out the fields whose ids are given, also a last one that is cut short, and changes nothing else; fewer than four bytes at the end stay."
    source := "Lib/zipfile/__init__.py:202-232", status := .proven
    prop := ``Zf.Extras, thm := some ``Zf.extras_proven
    notes := zfScope ++ "fields_all proves that every text of bytes is fields and one of the two ends, so split and strip are fixed for all bytes. split is taken at its end, not item by item; a class derived from _Extra is not modelled. Wrong functions: extra_wrong, readOne_wrong, split_wrong, strip_wrong (InfoWrong.lean)." },
  { id := "zf-end-record", pyFile := "Lib/zipfile/__init__.py", pyFns := ["_EndRecData64", "_EndRecData"]
    statement := "_EndRecData goes to the end, asks the place, and goes 22 bytes back; an OSError there is None. If the 22 bytes that are read start with the signature and end with two zeros, they are the record, with b''. Else it reads up to 65557 bytes from 65557 before the end, or from the start, and takes the last signature in them: None without one or if fewer than 22 bytes follow; the comment is what follows the record, up to the length it says. Either record goes through _EndRecData64: nothing changes if there are not 20 bytes before it or they do not start with the signature of a locator; fewer bytes from read are an OSError; a disk that is not 0 or more than one disk, a place after where the 64-bit record can be, no record there and none directly before the locator, or a record whose size or whose sum of size and offset does not fit, are BadZipFile each with its text; else signature, disks, numbers of members, size, offset and place are those of the 64-bit record, and the comment stays. Every seek and read is stated in its order, and what they raise goes on."
    source := "Lib/zipfile/__init__.py:285-402", status := .proven
    prop := ``Zf.Records, thm := some ``Zf.records_proven
    notes := zfScope ++ "The statement of each function has all its steps and holds for only one function. A read may give fewer or more bytes than asked for; what is made of a longer 22-byte record at the end is as in the source. Wrong functions: end64_wrong, rec_wrong (RecWrong.lean)." },
  { id := "zf-is-zipfile", pyFile := "Lib/zipfile/__init__.py", pyFns := ["_handle_prepended_data", "_check_zipfile", "is_zipfile"]
    statement := "_handle_prepended_data gives the offset of the record, and place - size - offset; with debug above 2 it prints first the offset, place - size, and that difference. _check_zipfile is False without an end record, True if number, size and offset are all 0, False if the two disks differ; else it seeks to place - size and is True exactly if size is at least 46 and 46 bytes can be read that start with the signature of the directory; an OSError anywhere is False and all else goes on. is_zipfile of an object with read asks its place, checks, and seeks back; else it opens the file and closes it in every case. An OSError or BadZipFile is not raised: the answer is that of the check if the check had one, else False. After a check that raised there is no seek back."
    source := "Lib/zipfile/__init__.py:235-283", status := .proven
    prop := ``Zf.Checks, thm := some ``Zf.checks_proven
    notes := zfScope ++ "hasattr(filename, 'read') is a step. Wrong functions: prep_wrong, check_wrong, is_wrong (RecWrong.lean)." },
  { id := "zf-end-found", pyFile := "Lib/zipfile/__init__.py", pyFns := ["_EndRecData64", "_EndRecData"]
    statement := "For a file in memory that is any bytes, an end record and a comment: _EndRecData gives the numbers of the record, the whole comment and the place of the record. Hypotheses: the numbers fit their fields; the comment is as long as the record says, under 65536; the signature of an end record is nowhere after the start of the record; and, for the first law, the bytes from the 20th before the record do not start with the signature of a locator. The second law has a 64-bit record and a locator, as _write_end_record writes them after the members and the directory, before the record, and any bytes in front of the archive: the numbers are then those of the 64-bit record, and the place that of it. It asks that the offset and size of the directory add up to its end, and that, if there is something in front, the signature of a 64-bit record is not by chance at the place the locator says."
    source := "Lib/zipfile/__init__.py:285-402", status := .proven
    prop := ``Zf.Found, thm := some ``Zf.found_proven
    notes := "The file is a list of bytes with a place (mem in Zf/Base.lean), both as BytesIO and as a file of the system. Wrong functions: found_wrong, found64_wrong. Direct tests: difftest/textlibs_laws.py zf-found, zf-found64." },
  { id := "zf-is-zipfile-position", pyFile := "Lib/zipfile/__init__.py", pyFns := ["_check_zipfile", "is_zipfile"]
    statement := "After is_zipfile gives an answer, a file in memory is at the place where it was before."
    source := "Lib/zipfile/__init__.py:254-270", status := .refuted, bug := some "textlibs-zip-is-zipfile-position"
    prop := ``Zf.Position, thm := some ``Zf.position_not
    notes := "Refuted by a file with a locator that says disk 1: BadZipFile from the check skips the seek back (:264) and is caught (:268)." },
  { id := "zf-from-file-root", pyFile := "Lib/zipfile/__init__.py", pyFns := ["ZipInfo.from_file"]
    statement := "ZipInfo.from_file of a directory that exists, with a name that is not empty, does not raise the IndexError of an empty text."
    source := "Lib/zipfile/__init__.py:624-660", status := .refuted, bug := some "textlibs-zip-from-file-root"
    prop := ``Zf.Root, thm := some ``Zf.root_not
    notes := "Refuted by '/': the loop at :648-649 takes the only character away and then looks at the first." },
  { id := "zf-info", pyFile := "Lib/zipfile/__init__.py", pyFns := ["_sanitize_filename", "ZipInfo.__init__", "ZipInfo._compresslevel", "ZipInfo.__repr__", "ZipInfo.is_dir"]
    statement := "_sanitize_filename gives the text before the first NUL with '/' for each os.sep and os.altsep. ZipInfo(name, date) sets orig_filename to the name, filename to the sanitized name, and date_time; an empty date is an IndexError and a year before 1980 a ValueError, with these three set; else every other slot gets its value: system 0 on Windows and 3 elsewhere, both versions 20, None for compress_level and _end_offset, b'' for comment and extra, 0 for the rest; header_offset, CRC and _raw_time stay unset, or as they were. _compresslevel reads and sets compress_level. repr has the class, the name, and each of method, mode, attributes, size and compressed size under its condition. is_dir is true exactly if the name ends with '/', or, where os.altsep is not None, with os.sep or os.altsep."
    source := "Lib/zipfile/__init__.py:404-516, 687-697", status := .proven
    prop := ``Zf.Infos, thm := some ``Zf.infos_proven
    notes := zfScope ++ "A ZipInfo is a record of its 21 slots. A date is a tuple of ints. The class name and stat.filemode are parameters; the repr of a text is the project's model of it. The difftest has os.sep and os.altsep of both platforms. Wrong functions: sanitize_wrong, init_wrong, level_wrong, repr_wrong, isDir_wrong (InfoWrong.lean)." },
  { id := "zf-header", pyFile := "Lib/zipfile/__init__.py", pyFns := ["ZipInfo.FileHeader", "ZipInfo._encodeFilenameFlags"]
    statement := "_encodeFilenameFlags with the flag 0x800 gives the name in ASCII, without it in cp437, and the flags without 0x800; if the name cannot be written so, it gives it in UTF-8 and the flags with 0x800, and a surrogate is the encoder's UnicodeEncodeError. FileHeader gives the signature, the fields packed in their order, the name and the extra field: a date with fewer than six items is an IndexError; crc and sizes are 0 with the flag 8, and an unset CRC is an AttributeError without it; zip64=None means: if a size is over 2**31 - 1; with 64 bits the extra field gets a field 1 with file_size and compress_size, both sizes in the header are 0xffffffff, and a size that does not fit 8 bytes is struct.error; extract_version and create_version are raised to 45 for 64 bits, 46 for bzip2, 63 for LZMA and Zstandard, and stay raised if what follows raises; the first field that does not fit is struct.error with its text."
    source := "Lib/zipfile/__init__.py:518-576", status := .proven
    prop := ``Zf.Headers, thm := some ``Zf.headers_proven
    notes := zfScope ++ "The items of a date are ints. ASCII, cp437 and UTF-8 are written out in Zf/Base.lean. Wrong functions: encode_wrong, header_wrong (InfoWrong.lean)." },
  { id := "zf-header-back", pyFile := "Lib/zipfile/__init__.py", pyFns := ["ZipInfo.FileHeader", "ZipInfo._encodeFilenameFlags"]
    statement := "A name without surrogates, with flags that are not negative, is always written, and decoding it as the reader does (:1601-1606), UTF-8 if the flags that are written have 0x800 and else cp437, gives the name back. A date from 1980 to 2107 with month under 16, day and hour under 32, minute and second under 64 is written as two numbers under 65536, from which the formulas of the reader (:1621-1622) give the date back with the second rounded down to an even number."
    source := "Lib/zipfile/__init__.py:518-576, 1601-1606, 1621-1622", status := .proven
    prop := ``Zf.HeaderLaws, thm := some ``Zf.headerLaws_proven
    notes := "The law of dates is about the first two lines of FileHeader (dosStamp). Wrong functions: name_wrong, date_wrong. Direct tests: difftest/textlibs_laws.py zf-name, zf-date." },
  { id := "zf-decode-extra", pyFile := "Lib/zipfile/__init__.py", pyFns := ["ZipInfo._decodeExtra"]
    statement := "_decodeExtra does the fields of extra in their order, as extra was at the start, and only those with id 1 and 0x7075; fewer than four bytes at the end do nothing, and a field that is cut short is BadZipFile with its id and length, after all before it was done. Field 1: file_size is taken from the first 8 bytes if it was 0xffffffff or 2**64 - 1, compress_size from the next 8 if it was 0xffffffff, header_offset from the next 8 if it was 0xffffffff; too few bytes are BadZipFile with the name of the first that is missing, and those before it stay set; other bytes are passed over. Field 0x7075: fewer than five bytes are BadZipFile; if the version is 1 and the crc is the one given, the rest is the name in UTF-8, sanitized; bad UTF-8 is BadZipFile, and an empty name is one warning and no change; else nothing is done."
    source := "Lib/zipfile/__init__.py:578-621", status := .proven
    prop := ``Zf.Decodes, thm := some ``Zf.decodes_proven
    notes := zfScope ++ "An unset header_offset is an AttributeError. warnings.warn is a step that may raise. Wrong functions: decode_wrong (InfoWrong.lean)." },
  { id := "zf-from-file", pyFile := "Lib/zipfile/__init__.py", pyFns := ["ZipInfo.from_file", "ZipInfo._for_archive"]
    statement := "from_file calls, in this order and with these arguments, os.fspath for a path-like object, os.stat, time.localtime of the mtime, splitdrive of arcname, or of the file's name if that is None, and normpath; without strict_timestamps a year before 1980 gives 1980-01-01 00:00:00 and one after 2107 gives 2107-12-31 23:59:59; then all separators in front of the name go, and a name of only separators is an IndexError; a directory gets '/' at its end, size 0 and the attribute 0x10; the attributes have the low 16 bits of the mode in their high half; else the size is that of os.stat; all other slots are as ZipInfo makes them, and its ValueError for a year before 1980 goes on. _for_archive takes SOURCE_DATE_EPOCH, if it is set and not empty, as int through time.gmtime, else time.localtime(time.time()), and sets date_time, the method and level that it is given, and the attributes: 0o40775 and 0x10 for a name that ends with '/', else 0o600; no other slot changes, and none at all if a call raises."
    source := "Lib/zipfile/__init__.py:624-685", status := .proven
    prop := ``Zf.Makers, thm := some ``Zf.makers_proven
    notes := zfScope ++ "arcname is None or a str; cls is ZipInfo. The archive of _for_archive is its compression and compresslevel. Wrong functions: from_wrong, clamp_wrong, dropSeps_wrong, for_wrong (InfoWrong.lean)." },
  { id := "zf-decrypter", pyFile := "Lib/zipfile/__init__.py", pyFns := ["_gen_crc", "_ZipDecrypter"]
    statement := "_gen_crc divides eight times by 0xEDB88320, lowest bit first; for a byte and a crc, the step through the table is eight divisions of crc ^ byte. _ZipDecrypter(pwd) makes the global table once and uses it again, starts with the three keys 0x12345678, 0x23456789, 0x34567890 and goes on with each byte of the password; each call gives every byte xored with the key byte of the third key, goes on with the plain byte, and keeps the keys for the next call."
    source := "Lib/zipfile/__init__.py:700-756", status := .proven
    prop := ``Zf.Decrypts, thm := some ``Zf.decrypts_proven
    notes := zfScope ++ "The numbers given to _gen_crc are not negative; the password and the text are bytes. _crctable is None or the table. Wrong functions: genCrc_wrong, table_wrong, decrypter_wrong (RecWrong.lean)." },
  { id := "zf-decrypt-encrypt", pyFile := "Lib/zipfile/__init__.py", pyFns := ["_ZipDecrypter"]
    statement := "A text of bytes that was encrypted with a password by an encrypter written from the description of the format comes back from _ZipDecrypter with that password, whatever the pieces are in which it is given."
    source := "Lib/zipfile/__init__.py:721-756", status := .proven
    prop := ``Zf.Crypts, thm := some ``Zf.crypt_law_entry
    notes := "The encrypter is `encrypt` in CompSpec.lean (APPNOTE 6.1.5 and 6.1.6). Password and text are bytes under 256. Wrong function: crypt_wrong. Direct test: difftest/textlibs_laws.py zf-crypt." },
  { id := "zf-methods", pyFile := "Lib/zipfile/__init__.py", pyFns := ["_check_compression", "_get_compressor", "_get_decompressor"]
    statement := "_check_compression accepts 0, and 8, 12, 14 and 93 if zlib, bz2, lzma and compression.zstd could be imported; without the module it is a RuntimeError with its name, and any other number a NotImplementedError. _get_compressor makes one object, with the level as it is given: compressobj(level, DEFLATED, -15), with -1 for None; BZ2Compressor(level) or BZ2Compressor(); LZMACompressor(); ZstdCompressor(level=level); None for any other number; a module that is missing is an AttributeError of None. _get_decompressor raises what _check_compression raises; else it is None for 0 and one new object for each other method, decompressobj(-15) for 8."
    source := "Lib/zipfile/__init__.py:840-898", status := .proven
    prop := ``Zf.Methods, thm := some ``Zf.methods_proven
    notes := zfScope ++ "The statement shows that the last branch of _get_decompressor (:893-898) is never reached, since the check raises first. Wrong functions: checkComp_wrong, compressor_wrong, decompressor_wrong (RecWrong.lean)." },
  { id := "zf-lzma", pyFile := "Lib/zipfile/__init__.py", pyFns := ["LZMACompressor.__init__", "LZMACompressor._init", "LZMACompressor.compress", "LZMACompressor.flush", "LZMADecompressor.__init__", "LZMADecompressor.needs_input", "LZMADecompressor.decompress"]
    statement := "A new LZMACompressor has no compressor. _init encodes the properties, decodes them for the filter, makes the compressor and keeps it, and gives 9, 4, the length of the properties in two bytes, and the properties. compress and flush call the method of the compressor with the same data; the first call of the two calls _init before and puts its bytes in front. A new LZMADecompressor has no decompressor, no bytes and eof False. needs_input is True without a decompressor, else its answer. decompress puts the bytes together until there are the four bytes of the header, the properties they announce and one byte more, and gives b'' until then; then it makes the decompressor with these properties, drops the bytes, and calls it with all that follows the header and the same max_length; later calls go to it directly; eof is read from it after each call."
    source := "Lib/zipfile/__init__.py:759-816", status := .proven
    prop := ``Zf.Lzmas, thm := some ``Zf.lzmas_proven
    notes := zfScope ++ "The filter with FILTER_LZMA1 and FORMAT_RAW are part of the steps and not looked at. Constant bodies: the two __init__. Wrong functions: lzInit_wrong, start_wrong, compress_wrong, flush_wrong, decInit_wrong, needs_wrong, dec_wrong (RecWrong.lean)." },
  { id := "zf-lzma-pieces", pyFile := "Lib/zipfile/__init__.py", pyFns := ["LZMACompressor._init", "LZMACompressor.compress", "LZMACompressor.flush", "LZMADecompressor.decompress"]
    statement := "With a coder that gives back its input and properties under 65536 bytes: any pieces of a text that is not empty, given to compress and then flush, and the result given to decompress in any other pieces, make one decoder, with the properties of the encoder; it gets exactly what the encoder gave, and the results together are the text."
    source := "Lib/zipfile/__init__.py:764-779, 798-816", status := .proven
    prop := ``Zf.LzmaPieces, thm := some ``Zf.lzma_law_entry
    notes := "Only the header and the pieces are the matter of the law; nothing is said of lzma. max_length is -1. Wrong function: lzma_wrong. Direct test, with the real lzma: difftest/textlibs_laws.py zf-lzma." },
  { id := "zf-shared", pyFile := "Lib/zipfile/__init__.py", pyFns := ["_SharedFile.__init__", "_SharedFile.tell", "_SharedFile.seek", "_SharedFile.read", "_SharedFile.close"]
    statement := "_SharedFile keeps the file and the place it is given, and looks up seekable of the file. tell gives its own place and does not touch the file. seek and read take the lock and give it back whatever happens; an exception of the release takes the place of the outcome. Under the lock they ask first whether a writer is open, and then raise a ValueError with its text and touch nothing. seek goes to its own place + offset if whence is 1, else passes offset and whence on; read goes to its own place first and passes n on; both then ask the file for its place, keep it, and seek gives it. If a call of the file raises, the kept place stays. After close, seek and read are an AttributeError of None. close gives the file up and then calls the callback; a second close does nothing."
    source := "Lib/zipfile/__init__.py:901-941", status := .proven
    prop := ``Zf.Shareds, thm := some ``Zf.shareds_proven
    notes := zfScope ++ "The file, the lock and the two callbacks are steps. That close passes the file to the callback is checked in the difftest. Wrong functions: shInit_wrong, shTell_wrong, shSeek_wrong, shRead_wrong, shClose_wrong (StreamWrong.lean)." },
  { id := "zf-shared-alone", pyFile := "Lib/zipfile/__init__.py", pyFns := ["_SharedFile.tell", "_SharedFile.seek", "_SharedFile.read"]
    statement := "Any number of _SharedFile readers of one file in memory, with any calls of read, seek and tell mixed in any order: the outcomes of one reader, also its exceptions, are those that its own calls give without the others, wherever the file is at the start. Hypotheses: no writer is open, and the lock can be taken and given back."
    source := "Lib/zipfile/__init__.py:901-941", status := .proven
    prop := ``Zf.Alone, thm := some ``Zf.shared_law_entry
    notes := "The calls come one after another; threads are not modelled. The bytes of the file do not change. Wrong function: shared_wrong. Direct test: difftest/textlibs_laws.py zf-shared." },
  { id := "zf-tellable", pyFile := "Lib/zipfile/__init__.py", pyFns := ["_Tellable.__init__", "_Tellable.write", "_Tellable.tell", "_Tellable.flush", "_Tellable.close"]
    statement := "_Tellable starts at offset 0. write passes the data on, adds what the file answers, not the length of the data, and gives that answer; if the file raises, the offset stays. tell is the offset. flush and close are one call of the file each, whose exception goes on, and the offset stays."
    source := "Lib/zipfile/__init__.py:944-961", status := .proven
    prop := ``Zf.Tellables, thm := some ``Zf.tellables_proven
    notes := zfScope ++ "write of the file answers an int; None, which some files give, is not modelled. __init__ has a constant body. Wrong functions: tellable_wrong (StreamWrong.lean)." },
  { id := "zf-ext-object", pyFile := "Lib/zipfile/__init__.py", pyFns := ["ZipExtFile.__init__", "ZipExtFile._init_decrypter", "ZipExtFile.__repr__", "ZipExtFile.readable", "ZipExtFile.seekable", "ZipExtFile.close"]
    statement := "ZipExtFile takes method, sizes, name and CRC from the entry, makes a decompressor for the method, whose exception goes on, and starts with an empty buffer. An entry without a CRC has no check. If fileobj.seekable() is true, the place of the file, the sizes and the crc are kept and the object can seek; an AttributeError of seekable() or tell() is caught and it cannot; every other exception goes on. A password that is not empty is tried last: a new decrypter, 12 bytes from the file, 12 less to read, and the last of them must be the second byte of _raw_time with the flag 8, else the highest byte of the CRC; another one is a RuntimeError with the original name; fewer than 12 bytes are an IndexError. repr has the name and, if it is not stored, the method, or [closed]. readable is True and seekable what was found at the start; both are a ValueError on a closed object. close closes the file only if it was told to, and the object is closed also if that raises."
    source := "Lib/zipfile/__init__.py:978-1053, 1084-1087, 1239-1249", status := .proven
    prop := ``Zf.ExtObject, thm := some ``Zf.extObject_proven
    notes := zfScope ++ "The object has all its attributes; those that are not set at first are none. An object whose __init__ raised is not used further. fileobj.seekable() answers a bool. An entry without a CRC on a file that can seek cannot seek, since the missing _running_crc is an AttributeError that is caught (:1012): stated as it is. crc32 is any function. Wrong functions: extInit_wrong, initDec_wrong, extRepr_wrong, ask_wrong, extClose_wrong (StreamWrong.lean)." },
  { id := "zf-ext-step", pyFile := "Lib/zipfile/__init__.py", pyFns := ["ZipExtFile._read2", "ZipExtFile._read1", "ZipExtFile._update_crc"]
    statement := "_read2(n) gives b'' if nothing of the member is left in the archive; else it reads once, max(n, 4096) bytes but not more than are left, counts what came, raises EOFError if nothing came, and decrypts. _read1(n) gives b'' at the end or for n under 1. Deflate: the unused tail of the decompressor first, and the file only for what is missing; stored: the file; the others: the file only if the decompressor wants input. Then deflate and the others give at most max(n, 4096) bytes, by a second call without a limit if the first raises a TypeError; the end is where the decompressor says so, or where nothing is left in the archive and it has no tail, or wants input; deflate is flushed there. The bytes are cut to what the size of the member still allows; at 0 is the end too. _update_crc goes on with the crc over them, and at the end a crc that is not the expected one is BadZipFile with the name, with the crc and the counts already changed; without an expected crc nothing is done."
    source := "Lib/zipfile/__init__.py:1124-1132, 1171-1237", status := .proven
    prop := ``Zf.ExtStep, thm := some ``Zf.extStep_proven
    notes := zfScope ++ "The three parts of _read1 are functions of their own: feed (:1177-1191), inflate (:1193-1214) and the rest. A decompressor without needs_input is one that answers True. Hypothesis of the part inflate: the AttributeError of None is not taken for a TypeError. A read may give more or fewer bytes than asked for. Wrong functions: read2_wrong, step_wrong, update_wrong (StreamWrong.lean)." },
  { id := "zf-ext-read", pyFile := "Lib/zipfile/__init__.py", pyFns := ["ZipExtFile.read", "ZipExtFile.read1", "ZipExtFile.peek", "ZipExtFile.readline"]
    statement := "read(n) and read1(n) with more than n bytes in the buffer give n of them and move the place in the buffer. Else they empty the buffer, and what it had comes before what the calls of _read1 give: read calls it with what is still missing, None and a negative n with 2**31 - 1, until there is enough or the end; read1 stops after the first call that gives something. What a call gives over n stays in the buffer. An exception of a call goes on, and what was read before it is lost. read of a closed object is a ValueError; read1 does not ask. peek(n) with fewer than n bytes in the buffer calls read(n) and puts the bytes back in front; it gives at most 512 bytes of the buffer, which can be more or fewer than n. readline without a limit gives a line that is whole in the buffer from there; else it is io.BufferedIOBase.readline with the same limit."
    source := "Lib/zipfile/__init__.py:1055-1122, 1134-1169", status := .proven
    prop := ``Zf.ExtReads, thm := some ``Zf.extReads_proven
    notes := zfScope ++ "Loops have fuel, and the statement is for every number of calls below it. BufferedIOBase.readline is a step here; readline with the real one is only tested, in zf-stream-more. Wrong functions: read_wrong, read1_wrong, peek_wrong, readline_wrong (StreamWrong.lean)." },
  { id := "zf-ext-seek", pyFile := "Lib/zipfile/__init__.py", pyFns := ["ZipExtFile.seek", "ZipExtFile.tell"]
    statement := "tell is the size of the member less what is still to come and what the buffer still has. tell and seek of a closed object are a ValueError, and io.UnsupportedOperation if the file cannot seek. seek counts from the start, the place or the end for whence 0, 1 and 2, any other is a ValueError, and moves a place before the start to the start and one after the end to the end. If the buffer has the place, only the place in it changes. A stored member that is not encrypted moves the file by the difference, less what the buffer had ahead, and its crc is not checked from then on. Else, for a place before the present one, the file goes back to the kept start, crc, counts and buffer are as at the start and decompressor and decrypter are new; then the bytes up to the place are read in calls of read of at most 2**24 bytes and dropped. The answer is tell()."
    source := "Lib/zipfile/__init__.py:1251-1322", status := .proven
    prop := ``Zf.ExtMoves, thm := some ``Zf.extMoves_proven
    notes := zfScope ++ "Going back, reading over bytes and tell are named by the functions rewind, skip and extTell; each has its own statement in this entry; that of skip says which calls of read it makes. Wrong functions: seek_wrong, tell_wrong (StreamWrong.lean)." },
  { id := "zf-ext-stream", pyFile := "Lib/zipfile/__init__.py", pyFns := ["ZipExtFile.__init__", "ZipExtFile._read2", "ZipExtFile._read1", "ZipExtFile._update_crc", "ZipExtFile.read", "ZipExtFile.read1", "ZipExtFile.peek", "ZipExtFile.seek", "ZipExtFile.tell"]
    statement := "A stored member of an archive in memory, opened at the start of its contents, with any bytes before and after them: any calls of read, read1, peek, seek and tell in any order raise nothing and give what the same calls give on a BytesIO of the contents, with two differences that the statement has. seek moves a place after the end back to the end. peek, which BytesIO does not have, gives the bytes that come next, at most 512 of them, and at least as many as were asked for if there are so many and that is not over 512, and the place stays. Hypotheses: the entry has the true sizes and the true crc, there is no password, the contents are at most 2**31 - 1 bytes, peek is asked for at least one byte, whence is 0, 1 or 2, and crc32 goes on from the crc of what came before, with the crc of b'' as start."
    source := "Lib/zipfile/__init__.py:978-1027, 1071-1082, 1089-1237, 1251-1322", status := .proven
    prop := ``Zf.Streams, thm := some ``Zf.stream_law_entry
    notes := "The bodies of the model themselves are run, not a second model. Only stored members without encryption: other methods, readline, and members of real archives are tested, not proved: difftest/textlibs_laws.py zf-stream-more, where read1 may give less than BytesIO. Wrong functions: stream_wrong. Direct test: zf-stream." },
  { id := "zf-write-file", pyFile := "Lib/zipfile/__init__.py", pyFns := ["_ZipWriteFile.__init__", "_ZipWriteFile._fileobj", "_ZipWriteFile.name", "_ZipWriteFile.mode", "_ZipWriteFile.writable", "_ZipWriteFile.write", "_ZipWriteFile.close"]
    statement := "_ZipWriteFile makes the compressor for the method and the level of the entry and starts with sizes and crc 0. _fileobj is the fp that the archive has now, name the filename of the entry, mode 'wb', writable() True. write of a closed object is a ValueError; an argument without the buffer protocol is a TypeError and changes nothing; else the size and the crc go on over its bytes, counted in bytes, the compressor gets them, its bytes, or without one the data, are written in one call, and the answer is the number of bytes given; the counts stay changed if a call raises. close does nothing the second time. The first time: the compressor is flushed and its bytes written; the entry gets both sizes, without a compressor the same, and the crc; without zip64 a size over 2**31 - 1 is a RuntimeError with its text, the file size first; with the flag 8 a descriptor with signature, crc and sizes, of 8 bytes each for zip64 and else 4, is written and start_dir is the place after it; else start_dir is the place now, and FileHeader(zip64) is written at header_offset and the file goes back; then the entry is appended to filelist and is the value of its name in NameToInfo. In every case, also after an exception, the archive's _writing is False and the object is closed. An archive without fp is an AttributeError of None."
    source := "Lib/zipfile/__init__.py:1325-1413", status := .proven
    prop := ``Zf.Writers, thm := some ``Zf.writers_proven
    notes := zfScope ++ "The entry in filelist and NameToInfo is a copy of its slots in the model; that it is the same object is checked in the difftest. A buffer is given by its bytes; one that is not contiguous is not modelled. The FileHeader is that of zf-header. mode and writable have constant bodies. Wrong functions: wrInit_wrong, wrAsks_wrong, wrWrite_wrong, wrClose_wrong (StreamWrong.lean)." }]
end PyLean.TextLibs
