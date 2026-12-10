import PyLean.Registry
import PyLean.ImportSys.ZipRefute
import PyLean.ImportSys.ZipCodeProps
import PyLean.ImportSys.ZipReprObj

/-!
Registry entries for `Lib/zipimport.py` (CPython 3.15.2). Model: `ImportSys/Zip.lean`
(`_read_directory`) and `ImportSys/ZipImp.lean` (the rest). Difftest: the `z*` functions of
`difftest/importsys_zip.py`, through `difftest/importsys_diff.py`; the generator builds real
archives (stored, deflate and zstd members, `.pyc`/`.py` pairs, zip64 records and extras,
comments, damaged bytes) and records every call zipimport makes to `marshal`, `_imp`, `time`,
`compile` and the decompressors, which the Lean side answers from that record.
-/

namespace PyLean.ImportSys.Zip

open PyLean.Registry

def zipEntries : List Entry := [
  { id := "importsys-zip-read-directory", pyFile := "Lib/zipimport.py"
    pyFns := ["_read_directory"]
    statement := "For every archive path, open_code behaviour and file contents: open_code's OSError becomes ZipImportError(\"can't open Zip file: \" + repr(archive), path=archive); the outer reads give 'can't read Zip file', 'not a Zip file' and 'corrupt Zip file' exactly at the source's checks, in its order; the EOCD is the last b'PK\\x05\\x06' in the last 65633 bytes read, and the zip64 end record is used instead exactly when the last b'PK\\x06\\x06' lies 76 bytes (record plus locator size) before it (no locator is parsed); every central-directory field is read at its APPNOTE offset; each entry checks the signature ('bad central directory'), short reads (EOFError), the name ('bad local header offset'), zip64 extras for each 0xFFFFFFFF field in size, file size, offset order; names decode as UTF-8 under flag 0x800 and cp437 otherwise; after the loop, the keys are exactly the listed names plus every parent directory reached from one by repeating name[:name.rstrip('/').rfind('/') + 1], each added as None, listed entries keeping their values; the loop runs exactly count times."
    source := "Lib/zipimport.py:296-523; APPNOTE.TXT 4.3.12-4.3.16, 4.5.3"
    status := .proven, prop := ``ReadDirOuter, thm := some ``readDirOuter_proven
    notes := "One entry over the parser's parts: ReadDirOuter (open and outer read), ReadBodyRules, EndRecordRules (EOCD search, zip64 locator and record), CdLoopRules, CdEntryRules (every offset pinned through fld), Zip64ExtraRules, Take64Rules, DecodeNameRules (utf8Decode strict per Unicode Table 3-7, the cp437 table), ImplicitDirsRules (clause 3: the key set after :508-519 is exactly the listed names and their IsAnc ancestors, proven by a closure invariant over the for loop whatever the key order and early breaks), all in ImportSys/ZipProps.lean. Wrong-function test: reading the size at 22 instead of 20 fails CdEntryRules; searching the first EOCD instead of the last fails EndRecordRules; skipping the zip64 offset when only the offset is 0xFFFFFFFF fails Zip64ExtraRules; decoding cp437 under flag 0x800 fails DecodeNameRules; adding no parent directories (implicitDirs := id) fails ImplicitDirsRules clause 3 for a single entry 'a/b' ('a/' must be a key); adding only the immediate parent fails it for 'a/b/c'; adding any other key fails its other direction. Difftest zread on 3.15.2 at 100%." },
  { id := "importsys-zip64-extra-local", pyFile := "Lib/zipimport.py"
    pyFns := ["_read_directory"]
    statement := "A zip64 extended-information block in a central-directory record is read on its own: data after it (another extra block, or the file comment) does not change the sizes and offset taken from it."
    source := "Lib/zipimport.py:421-422, 455-491; APPNOTE.TXT 4.5.1, 4.5.3"
    status := .refuted, prop := ``Zip64ExtraLocal, thm := some ``zip64ExtraLocal_refuted
    bug := some "importsys-zip64-extra-trailing-data"
    notes := "Cause: extra_data is everything after the name, extra field and file comment together (header_size - name_size, :421-422); the zip64 branch counts values as (len(extra_data) - 4) // 8 and requires (len(extra_data) - 4) % 8 == 0 and at most 3 (:463-467) instead of using the block's size. Counterexample: a one-value block (size 8) followed by the 2-byte comment 'cm': (14 - 4) % 8 != 0 gives 'can't read header extra', while the block alone gives file size 6. zipfile reads the same archive." },
  { id := "importsys-zip-read-directory-errors", pyFile := "Lib/zipimport.py"
    pyFns := ["_read_directory"]
    statement := "For a regular file, _read_directory fails only with ZipImportError or the EOFError of a truncated central-directory header: no internal exception leaks out of the parser."
    source := "obvious invariant; Lib/zipimport.py:216-226 (_get_files catches only ZipImportError)"
    status := .refuted, prop := ``ReadDirErrors, thm := some ``readDirErrors_refuted
    bug := some "importsys-zip64-extra-missing-value"
    notes := "The 116-byte archive emptyZip64Archive: a central-directory size of 0xFFFFFFFF with a zip64 block holding no value makes values.pop(0) raise IndexError('pop from empty list') (:476)." },
  { id := "importsys-zip-get-files", pyFile := "Lib/zipimport.py"
    pyFns := ["zipimporter._get_files", "zipimporter.invalidate_caches"]
    statement := "For every cache state and _read_directory outcome: a cached archive returns its dict unchanged; otherwise _read_directory(self.archive) is called, its dict is stored and returned, its ZipImportError gives {} with nothing stored, any other exception propagates. invalidate_caches returns None, removes exactly this archive's entry (others and the other globals kept), and the next _get_files reads the archive again."
    source := "Lib/zipimport.py:216-231"
    status := .proven, prop := ``GetFilesRules, thm := some ``getFilesRules_proven
    notes := "Second property InvalidateCachesRules / invalidateCachesRules_proven (ImportSys/ZipImpProps.lean). The cache is a list in insertion order with cacheSet and dropKey (dict assignment and pop). Wrong-function test: caching {} on ZipImportError fails clause 3; catching every exception fails clause 4; clearing the whole cache fails the 'others kept' clause; not dropping the entry fails the re-read clause. Difftest zread/zinit/zcode etc. call _get_files through the methods." },
  { id := "importsys-zip-module-info", pyFile := "Lib/zipimport.py"
    pyFns := ["_get_module_path", "_get_module_info", "_is_dir", "zipimporter.is_package"]
    statement := "_get_module_path is the prefix plus the name after the last dot; _get_module_info answers True when path + '/__init__.pyc' or '/__init__.py' is a key, else False when path + '.pyc' or '.py' is, else None, in every cache state (a ZipImportError from _read_directory reads as {}, other exceptions propagate); _is_dir calls _get_files in every cache state and tests path + '/' (cached: no change; uncached: the archive is read again and stored, False on its ZipImportError, other exceptions propagate); is_package raises ZipImportError(\"can't find module \" + repr(fullname), name=fullname) on None and returns the flag otherwise."
    source := "Lib/zipimport.py:197-206, 243-271"
    status := .proven, prop := ``ModuleInfoRules, thm := some ``moduleInfoRules_proven
    notes := "Second property IsPackageRules / isPackageRules_proven. Wrong-function test: testing '.py' before '/__init__.py' fails clause 3 for an archive holding both; splitting at the first dot fails clause 2; a missing name= fails IsPackageRules; an _is_dir that answers False without calling _get_files on an uncached archive fails clause 8 (the read and cached dict are pinned). Difftest zispkg, zfind on 3.15.2." },
  { id := "importsys-zip-find-spec", pyFile := "Lib/zipimport.py"
    pyFns := ["zipimporter.find_spec", "zipimporter.get_resource_reader"]
    statement := "find_spec calls spec_from_loader(fullname, self, is_package=ispkg) exactly when _get_module_info finds the module, with its outcome and state; otherwise _is_dir(modpath) runs from the state _get_module_info left (re-reading an uncached archive): True gives a namespace spec (fullname, search location archive + '/' + modpath), False None, its exception propagates; exceptions of _get_module_info propagate. From an uncached state (after invalidate_caches): an unreadable archive (ZipImportError) gives None with nothing cached, other read errors propagate, a readable one without the module gives the namespace spec exactly when modpath + '/' is a key, with the dict cached. get_resource_reader propagates a failing 'from importlib.readers import ZipReader' and otherwise returns ZipReader(self, fullname)."
    source := "Lib/zipimport.py:98-123, 209-213"
    status := .proven, prop := ``FindSpecRules, thm := some ``findSpecRules_proven
    notes := "Second property ResourceReaderRules / resourceReaderRules_proven. spec_from_loader is the callback specFromLoader (it calls back into get_filename, so it runs in the state monad). Wrong-function test: passing is_package=False fails clause 1; a search location without the archive fails clause 2; returning a namespace spec for a missing directory fails clause 3; returning a namespace spec when the archive became unreadable fails clause 6; skipping the re-read in _is_dir fails clause 8. Difftest zfind on 3.15.2 (spec_from_loader is the real one; the Lean side mirrors spec_from_file_location through get_filename)." },
  { id := "importsys-zip-get-data-internal", pyFile := "Lib/zipimport.py"
    pyFns := ["_get_data", "_get_zlib_decompress_func", "_get_zstd_decompressor_class", "_zstd_decompress"]
    statement := "_get_data: a None entry is a TypeError; the local header read propagates open_code and read exceptions, wraps seek's OSError as 'can't read Zip file', gives EOFError for a short header, ZipImportError('bad local file header: ' + repr(archive)) without PK\\x03\\x04, skips the local name and extra lengths read at bytes 26 and 28, and gives OSError(\"zipimport: can't read data\") for short data; then compression 0 returns the raw bytes, 8 loads zlib (an Exception is \"can't decompress data; zlib not available\", a BaseException propagates) and returns decompress(raw, -15), 93 runs _zstd_decompress (an Exception is 'could not decompress zstd data'), anything else is 'zipimport: unsupported compression N'. The zlib and zstd loaders are cached, refuse re-entry while their import runs, always clear the in-progress flag, and convert only Exception. _zstd_decompress rejects empty data and decodes frame by frame, failing when a frame does not reach its end."
    source := "Lib/zipimport.py:566-697"
    status := .proven, prop := ``GetDataZRules, thm := some ``getDataZRules_proven
    notes := "Also ReadLocalRules, DecompressorRules and ZstdRules (ImportSys/ZipImpProps.lean). The imports and decompressors are fallible callbacks over the module globals (ZState), so re-entry from an archive holding zlib.py is expressible. isException excludes BaseException-only classes (KeyboardInterrupt, SystemExit, GeneratorExit). Wrong-function test: reading the local name length at 28 fails ReadLocalRules; not clearing _importing_zlib on failure fails DecompressorRules clause 3; converting KeyboardInterrupt fails clause 4; accepting a frame without eof fails ZstdRules clause 8. Difftest zdata, zcode, zsrc on 3.15.2 with stored, deflate and zstd members and damaged archives; the decompressor results are recorded from CPython." },
  { id := "importsys-zip-unmarshal-code", pyFile := "Lib/zipimport.py"
    pyFns := ["_unmarshal_code", "_eq_mtime", "_get_mtime_and_size_of_source", "_parse_dostime", "_get_pyc_source"]
    statement := "_unmarshal_code: _classify_pyc's exception propagates; a hash-based pyc with checking on reads the source through _get_pyc_source, hashes exactly those bytes and validates (each failure propagates, no source skips the check); checking off reads nothing; a timestamp pyc compares data[8:12] with the source mtime within 1 second and data[12:16] with its size, returning None when either differs and the mtime is non-zero; then marshal.loads(data[16:]) must give a code object, else TypeError('compiled module ' + repr(pathname) + ' is not a code object'). _get_mtime_and_size_of_source turns KeyError, IndexError and TypeError (a missing key, an implicit-directory None entry) into (0, 0) and returns (mktime of the DOS fields, uncompressed size); _parse_dostime passes exactly the six bit fields; _get_pyc_source returns None for a missing source and _get_data otherwise; both assert a 'c'/'o' suffix."
    source := "Lib/zipimport.py:703-811"
    status := .proven, prop := ``UnmarshalRules, thm := some ``unmarshalRules_proven
    notes := "Also MtimeAndSizeRules, ParseDostimeRules (with the example 0x5A21/0x6C2F = 2025-01-01 13:33:30) and PycSourceRules (ImportSys/ZipCodeProps.lean). marshal.loads, _imp.source_hash, time.mktime are fallible callbacks; mktime's float result is modelled by its integer value. The model records ImportError's name, not path. Scope: assert under -O is not modelled. Wrong-function test: comparing mtimes exactly fails clause 12 for a 1-second difference; checking size when the mtime is 0 fails clause 9; hashing the pyc instead of the source fails clause 4; catching AssertionError fails MtimeAndSizeRules clause 1. Difftest zcode on 3.15.2 with stale, fresh, hash-checked and unchecked pycs." },
  { id := "importsys-zip-module-code", pyFile := "Lib/zipimport.py"
    pyFns := ["_get_module_code", "zipimporter.get_code", "zipimporter.get_filename", "_compile_source", "_normalize_line_endings"]
    statement := "The _get_module_code loop over /__init__.pyc, /__init__.py, .pyc, .py: a KeyError from the lookup continues, other lookup exceptions propagate, a None entry is TypeError, a source entry with compile_source False returns (None, ispackage, modpath) unread, _get_data's exception propagates, bytecode goes through _unmarshal_code(self, modpath, fullpath, fullname, data) (a code returns, None continues, ImportError continues and is remembered, other exceptions propagate), source goes through compile of the normalized bytes with modpath and fullname; at the end 'module load failed: ' + str(import_error) or \"can't find module \" + repr(fullname), both with name=fullname. get_code returns the code, get_filename the modpath with compile_source False. _normalize_line_endings, for every byte string: every \\r\\n becomes one \\n, every \\r not followed by \\n becomes \\n, every other byte is kept, and _compile_source compiles exactly that."
    source := "Lib/zipimport.py:125-132, 158-168, 243-248, 756-765, 816-849"
    status := .proven, prop := ``ModuleCodeStepRules, thm := some ``moduleCodeStepRules_proven
    notes := "Also SearchOrderIs, GetCodeRules and LineEndingRules (ImportSys/ZipCodeProps.lean). Wrong-function test: catching every exception from _unmarshal_code fails clause 9; compiling with compile_source False fails clause 4; LineEndingRules is four recursion equations quantified over all inputs (they determine the function): replacing \\r before \\r\\n fails clause 2, replacing only the first \\r\\n and then every \\r fails clause 2 on b'\\r\\n\\r\\n' (it gives three newlines), keeping a lone \\r fails clause 3; forgetting the last ImportError fails clause 12. Difftest zcode, zfname on 3.15.2." },
  { id := "importsys-zip-pyc-reject-skipped", pyFile := "Lib/zipimport.py"
    pyFns := ["_get_module_code"]
    statement := "The _get_module_code loop skips a .pyc whose header the pyc checks reject and goes on to the next suffix (the .py), as SourceLoader.get_code does for the same rejections."
    source := "Lib/zipimport.py:833-840 (comment 'bad magic number or non-matching mtime in byte code, try next'); Lib/importlib/_bootstrap_external.py (SourceLoader.get_code catches (ImportError, EOFError))"
    status := .refuted, prop := ``PycRejectSkipped, thm := some ``pycRejectSkipped_refuted
    bug := some "importsys-zip-truncated-pyc-eoferror"
    notes := "A 6-byte m.pyc (valid magic, truncated header) next to m.py: _classify_pyc raises EOFError, which except ImportError does not catch, so get_code('m') raises EOFError instead of compiling m.py; get_filename('m') (compile_source False still unmarshals bytecode) raises it too, instead of returning the m.py path." },
  { id := "importsys-zip-get-source", pyFile := "Lib/zipimport.py"
    pyFns := ["zipimporter.get_source"]
    statement := "get_source: _get_module_info's exception propagates, None raises ZipImportError(\"can't find module \" + repr(fullname), name=fullname); the key is _path_join(path, '__init__.py') for a package and path + '.py' otherwise; a KeyError (missing key or from _get_files) gives None, other exceptions propagate; the entry's _get_data result is decoded as strict UTF-8 (UnicodeDecodeError on failure)."
    source := "Lib/zipimport.py:171-193"
    status := .proven, prop := ``GetSourceRules, thm := some ``getSourceRules_proven
    notes := "utf8Decode is the strict decoder of DecodeNameRules. Wrong-function test: using '/__init__.pyc' for a package fails clause 5; returning None for a missing module fails clause 2; decoding with errors='replace' fails clause 8. Difftest zsrc on 3.15.2." },
  { id := "importsys-zip-get-data", pyFile := "Lib/zipimport.py"
    pyFns := ["zipimporter.get_data"]
    statement := "get_data(pathname): the key is pathname without a leading archive + '/'; a KeyError (missing key or from _get_files) raises OSError(0, '', key), other exceptions propagate, a None entry gives b'', an entry gives _get_data(self.archive, entry)."
    source := "Lib/zipimport.py:135-154"
    status := .proven, prop := ``GetDataRules, thm := some ``getDataRules_proven
    notes := "OSError(0, '', key) is compared by its str, '[Errno 0] : ' + repr(key). Wrong-function test: not stripping the archive prefix fails clause 1; returning b'' for a missing key fails clause 4; raising for a None entry fails clause 5. Difftest zdata on 3.15.2 with absolute, relative and directory paths." },
  { id := "importsys-zip-repr", pyFile := "Lib/zipimport.py"
    pyFns := ["zipimporter.__repr__"]
    statement := "repr(zipimporter), for any values of self.archive, the global path_sep and self.prefix: the steps read archive, format it, read path_sep, format it, read prefix, format it, in that order, an exception at any step propagating with nothing after it run; FORMAT_SIMPLE uses an exact str as is and otherwise calls __format__(v, '') once, propagating its exception, using a str result and raising TypeError('<T>.__format__() must return a str, not <R>') for a non-str one; the result is '<zipimporter object \"' + archive + path_sep + prefix + '\">' of the three formatted texts. With exact-str attributes and path_sep '/' this is ZReprRules: exact text, injective per field, and composed with __init__."
    source := "Lib/zipimport.py:234-235; Python/bytecodes.c:5883-5897; Objects/abstract.c:853-908"
    status := .proven, prop := ``ZReprFull, thm := some ``zReprFull_proven
    notes := "Model ZipReprObj.lean (zreprObj, fmtSimple); the __format__ lookup and the exact-int fast path are the fmtCall callback. Wrong-function test: a str + join (no __format__ call) fails clause 9 and zreprObj_formats_object; swapping archive and prefix fails clause 7; reading prefix before path_sep fails clauses 3-5 (state order); a hard-coded '/' instead of the global fails clause 7. Difftest zrepr on 3.15.2: archive, prefix and path_sep set to exact strs, str subclasses with their own __format__, pathlib paths, ints, objects whose __format__ raises or returns a non-str, and deleted attributes." },
  { id := "importsys-zip-init", pyFile := "Lib/zipimport.py"
    pyFns := ["zipimporter.__init__"]
    statement := "zipimporter(path): a non-str is TypeError('expected str, not ' + repr(type(path))), '' is ZipImportError('archive path is empty', path=''); the loop stats the path and on OSError/ValueError backs up one element with _path_split ('not a Zip file' when that does not shorten it), propagates other exceptions, rejects a non-regular file with 'not a Zip file'; the archive is read with _read_directory only when not cached (its exception propagates with the cache unchanged); prefix is the stripped elements joined in path order plus '/' when not empty."
    source := "Lib/zipimport.py:62-95"
    status := .proven, prop := ``ZinitRules, thm := some ``zinitRules_proven
    notes := "Also BackUpRules / backUpRules_proven. Scope: POSIX (alt_path_sep is empty). Fuel: the path gets shorter each step, len(path) + 1 steps. Wrong-function test: reading the archive when cached fails clause 4; joining the prefix in reverse fails the prefix clause for 'a.zip/x/y'; catching every stat exception fails BackUpRules clause 3. Difftest zinit on 3.15.2 with real paths into and below archives, directories, missing files." }
]

end PyLean.ImportSys.Zip
