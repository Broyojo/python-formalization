import PyLean.Registry
import PyLean.ImportSys.ExtFsProps
import PyLean.ImportSys.ExtLoadProps

/-!
Registry entries for `Lib/importlib/_bootstrap_external.py` beyond the pyc and cache-path
functions (`ImportSys/Ext*.lean`); appended to `PyLean.ImportSys.entries`.
-/

namespace PyLean.ImportSys

open PyLean.Registry

def extEntries : List Entry := [
  { id := "importsys-make-relax-case", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["_make_relax_case"]
    statement := "For every sys.platform, sys.flags.ignore_environment and _os.environ, the closure _make_relax_case() returns answers False when the platform starts with none of cygwin, darwin, ios, tvos, watchos, win; otherwise it answers not ignore_environment and KEY in _os.environ, where KEY is the str 'PYTHONCASEOK' for a platform starting with 'win' and b'PYTHONCASEOK' otherwise."
    source := "Lib/importlib/_bootstrap_external.py:53-74"
    status := .proven, prop := ``Ext.MakeRelaxCase, thm := some ``Ext.makeRelaxCase_proven
    notes := "The closure is modelled as the key it captured (none: the always-False closure); sys.flags and _os.environ are read when it is called. Wrong-function test: an always-False closure fails clause 2 (ignore False, key present); a str key for darwin fails clause 3; ignoring ignore_environment fails clauses 2-3. Difftest relax on 3.15.2 with _bootstrap_external.sys and ._os replaced (platforms linux, darwin, win32, Win32, cygwin, cygwinx, ios, tvos, watchos, winx, dar, '', wasi; environ with str and bytes keys)." },
  { id := "importsys-path-mode-type", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["_path_stat", "_path_is_mode_type", "_path_isfile", "_path_isdir"]
    statement := "For every _os (stat and getcwd may return or raise anything) and str path: _path_is_mode_type(path, mode) is (st_mode & 0o170000) == mode when _os.stat(path) returns, False when it raises an OSError, and propagates any other exception (e.g. ValueError for an embedded NUL); _path_isfile is that with 0o100000; _path_isdir is that with 0o040000 for a non-empty path, and for '' calls _os.getcwd() first, propagating its exception of any class (OSError included) and otherwise testing the working directory."
    source := "Lib/importlib/_bootstrap_external.py:145-173"
    status := .proven, prop := ``Ext.PathModeType, thm := some ``Ext.pathModeType_proven
    notes := "Scope: str paths, OSError told apart by class name (built-in subclasses listed in Ext.osErrorNames). Wrong-function test: catching every exception fails clause 3; mode & 0o777 fails clause 1 for a directory; isdir catching getcwd's OSError fails clause 10; isdir testing '' instead of the cwd fails clause 11. Difftest isfile/isdir/ismode on 3.15.2 with _bootstrap_external._os replaced by a stat table (modes with high bits, missing entries, OSError subclasses, ValueError, TypeError) and a getcwd that returns or raises." },
  { id := "importsys-path-abspath", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["_path_abspath", "_path_isabs"]
    statement := "For every _os and str path (POSIX): a path starting with '/' is returned unchanged without calling getcwd; otherwise _os.getcwd()'s exception propagates, and its result c gives _path_join(c, rest) for a path './' + rest and _path_join(c, path) for any other path (including '' and '.')."
    source := "Lib/importlib/_bootstrap_external.py:185-197"
    status := .proven, prop := ``Ext.PathAbspath, thm := some ``Ext.pathAbspath_proven
    notes := "Only one leading './' is removed (removeprefix), so './/a' keeps '/a'. Wrong-function test: calling getcwd for an absolute path fails clause 1 when getcwd raises; lstrip of './' fails clause 3 for '././a'; os.path.normpath-style results fail clause 4 for '../a'. The Windows _path_isabs (:177-182) is excluded. Difftest abspath on 3.15.2 with a fake getcwd." },
  { id := "importsys-calc-mode", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["_calc_mode", "_path_stat"]
    statement := "For every _os and str path, _calc_mode(path) is st_mode | 0o200 when _os.stat(path) returns, 0o666 when it raises an OSError, and propagates any other exception."
    source := "Lib/importlib/_bootstrap_external.py:370-379"
    status := .proven, prop := ``Ext.CalcMode, thm := some ``Ext.calcMode_proven
    notes := "Wrong-function test: returning st_mode unchanged fails clause 1 for 0o444; 0o644 on failure fails clause 2; catching every exception fails clause 3. Difftest calcmode on 3.15.2." },
  { id := "importsys-write-atomic", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["_write_atomic"]
    statement := "For every outcome of _os.open, the write through _io.open(fd, 'wb'), _os.replace and _os.unlink, and every str path and non-negative mode: _write_atomic opens T = f'{path}.{id(path)}' with O_EXCL|O_CREAT|O_WRONLY and mode & 0o666, and an exception there propagates with nothing else called; an OSError from the write or from replace(T, path) calls unlink(T) and re-raises it, unless unlink raises a non-OSError, which propagates instead; a non-OSError from the write or replace propagates without unlink; otherwise open, write, replace in that order and None."
    source := "Lib/importlib/_bootstrap_external.py:200-219"
    status := .proven, prop := ``Ext.WriteAtomic, thm := some ``Ext.writeAtomic_proven
    notes := "The calls are returned as a log (WOp) so the statement fixes which are made and in what order. Scope: the _io.open, write and close of the with block are one fallible step. Wrong-function test: unlinking after an open failure fails clause 1; unlinking for a ValueError fails clause 4; raising unlink's OSError instead of the original fails clauses 2-3; skipping replace fails clause 5. Difftest watomic on 3.15.2 with fake _os/_io recording the calls (the temporary name compared as f'{path}.{id(path)}')." },
  { id := "importsys-check-name", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["_check_name", "FileLoader.get_filename", "ExtensionFileLoader.get_filename"]
    statement := "For every self.name read (any value or exception), self.path read and method: the _check_name wrapper with name None reads self.name (its exception propagating) and passes it to the method; with a str name it reads self.name, raises ImportError('loader for SELF cannot handle NAME', name=NAME) when self.name != name, and otherwise passes name; FileLoader.get_filename and ExtensionFileLoader.get_filename then return self.path (its exception propagating)."
    source := "Lib/importlib/_bootstrap_external.py:382-410, 918-921, 1055-1058"
    status := .proven, prop := ``Ext.CheckNameRules, thm := some ``Ext.checkNameRules_proven
    notes := "Scope: the name argument is a str or None (a fullname); self.name is any Val (str, int, None, SimpleNamespace), formatted with %s and compared with !=. The _wrap copying of __name__/__doc__ (:398-407) has no effect on calls and is not modelled. Wrong-function test: skipping the check fails clause 4; reading self.name only when name is None fails clause 3; returning name instead of self.path fails clauses 6-7. Difftest checkname on 3.15.2: FileLoader and ExtensionFileLoader subclasses whose name/path are properties returning str, int, None, namespaces or raising; name omitted, None, equal and different." },
  { id := "importsys-lb-is-package", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["_LoaderBasics.is_package"]
    statement := "For every get_filename (returning a str or raising) and str fullname: its exception propagates; otherwise is_package is True exactly when the last '/'-component of the file name is '__init__' or '__init__.X' with X dot-free, and the last dot-component of fullname is not '__init__'."
    source := "Lib/importlib/_bootstrap_external.py:734-740"
    status := .proven, prop := ``Ext.LbIsPackageRules, thm := some ``Ext.lbIsPackageRules_proven
    notes := "The characterisation is proved from the rsplit/rpartition models through rfind lemmas, not restated. '__init__' with no extension counts as a package file; '__init__.a.b' does not. Wrong-function test: filename == '__init__.py' fails for '__init__.so' and '__init__'; ignoring fullname fails for 'a.__init__'; startswith('__init__') fails for '__init__.a.b'. Difftest lbispkg on 3.15.2." },
  { id := "importsys-ext-is-package", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["ExtensionFileLoader.is_package"]
    statement := "For every self.path read and EXTENSION_SUFFIXES, whatever fullname: the read's exception propagates; otherwise the result is True exactly when the last '/'-component of the path equals '__init__' + s for some suffix s."
    source := "Lib/importlib/_bootstrap_external.py:1041-1045"
    status := .proven, prop := ``Ext.ExtIsPackageRules, thm := some ``Ext.extIsPackageRules_proven
    notes := "Wrong-function test: an endswith test fails for 'x__init__.so'; any use of fullname is excluded by the model's signature (the difftest varies it). Difftest extispkg on 3.15.2 with EXTENSION_SUFFIXES replaced (empty, [''], several)." },
  { id := "importsys-lb-exec-module", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["_LoaderBasics.exec_module"]
    statement := "For every module.__name__ read, get_code, module.__dict__ read and exec: the __name__ read, then get_code(name), propagate their exceptions; a None code reads __name__ again (its exception propagating) and raises ImportError('cannot load module NAME when get_code() returns None') with its repr, without reading __dict__; otherwise the __dict__ read's exception propagates, else exec(code, __dict__)'s outcome is the result."
    source := "Lib/importlib/_bootstrap_external.py:745-751"
    status := .proven, prop := ``Ext.LbExecModuleRules, thm := some ``Ext.lbExecModuleRules_proven
    notes := "The second __name__ read is a separate parameter (the source reads module.__name__ twice). Wrong-function test: executing a None code fails clause 4; reading __dict__ before get_code fails clause 2 when both raise; using the first read for the message fails clause 3. Difftest lbexec on 3.15.2: module classes with __name__/__dict__ properties that raise, get_code returning None, a code object or raising, code that raises." },
  { id := "importsys-path-stats", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["SourceLoader.path_mtime", "SourceLoader.path_stats", "SourceFileLoader.path_stats", "_path_stat"]
    statement := "SourceLoader.path_stats with the default path_mtime raises OSError(); with an overriding path_mtime its exception propagates and its value v gives {'mtime': v}. SourceFileLoader.path_stats propagates _os.stat's exception and otherwise gives {'mtime': st_mtime, 'size': st_size}."
    source := "Lib/importlib/_bootstrap_external.py:145-152, 756-776, 942-945"
    status := .proven, prop := ``Ext.PathStatsRules, thm := some ``Ext.pathStatsRules_proven
    notes := "Wrong-function test: a default path_mtime returning 0 fails clause 1; catching OSError fails clause 2; dropping 'size' fails clause 5. Difftest pathstats/sflpathstats on 3.15.2." },
  { id := "importsys-cache-bytecode", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["SourceLoader._cache_bytecode", "SourceFileLoader._cache_bytecode", "_calc_mode"]
    statement := "SourceLoader._cache_bytecode(source_path, cache_path, data) is self.set_data(cache_path, data). SourceFileLoader._cache_bytecode(source_path, bytecode_path, data) calls self.set_data(bytecode_path, data, _mode=M) with M = st_mode | 0o200 of the source file, or 0o666 when its stat raises an OSError; another stat exception propagates without calling set_data."
    source := "Lib/importlib/_bootstrap_external.py:370-379, 778-786, 947-950"
    status := .proven, prop := ``Ext.CacheBytecodeRules, thm := some ``Ext.cacheBytecodeRules_proven
    notes := "Wrong-function test: passing source_path to set_data fails clause 1; stat'ing the bytecode path fails clause 2; a fixed mode fails clause 2. Difftest cachebc on 3.15.2 recording the set_data call." },
  { id := "importsys-set-data", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["SourceFileLoader.set_data", "_write_atomic", "_path_isdir"]
    statement := "For every _os (stat, getcwd, mkdir) and outcome of _write_atomic's calls, SourceFileLoader.set_data(path, data, _mode) walks up from _path_split(path)[0] while the parent is non-empty and not _path_isdir (a non-OSError from stat propagating with no call made), then mkdirs the missing directories outermost first (FileExistsError continues; another OSError returns None without writing; another exception propagates), then _write_atomic(path, data, _mode), swallowing its OSError and propagating anything else; the result is None, and the calls are made in that order."
    source := "Lib/importlib/_bootstrap_external.py:952-980"
    status := .proven, prop := ``Ext.SetDataRules, thm := some ``Ext.setDataRules_proven
    notes := "The while loop is missingDirs (well-founded on the parent's length), the for loop makeDirs; each branch is a clause. Wrong-function test: mkdir in appended (innermost-first) order fails clause 6 for two missing levels; continuing after PermissionError fails clause 8; swallowing a ValueError from mkdir fails clause 9; propagating _write_atomic's OSError fails clause 13. Difftest setdata on 3.15.2 with a stat table, mkdir outcomes per path and the _write_atomic fakes, comparing the call log." },
  { id := "importsys-get-source", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["SourceLoader.get_source"]
    statement := "For every get_filename, get_data and decode_source: get_filename's exception propagates; an OSError from get_data(path) becomes ImportError('source not available through get_data()', name=fullname); another exception propagates; otherwise the result is decode_source(source_bytes)."
    source := "Lib/importlib/_bootstrap_external.py:795-803"
    status := .proven, prop := ``Ext.GetSourceRules, thm := some ``Ext.getSourceRules_proven
    notes := "decode_source is a parameter (its row is separate). The __cause__ set by 'from exc' is not modelled. Wrong-function test: wrapping every exception fails clause 3; not wrapping OSError fails clause 2. Difftest getsource on 3.15.2 with decode_source replaced." },
  { id := "importsys-sourceless-get-code", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["SourcelessFileLoader.get_code"]
    statement := "For every get_filename, get_data and marshal.loads: their exceptions propagate in that order; _classify_pyc(data, fullname, {'name': fullname, 'path': path})'s exception propagates before loads runs; otherwise, whatever the flags, the result is _compile_bytecode(data[16:], name=fullname, bytecode_path=path) with no source path."
    source := "Lib/importlib/_bootstrap_external.py:987-1001"
    status := .proven, prop := ``Ext.SlessGetCodeRules, thm := some ``Ext.slessGetCodeRules_proven
    notes := "_classify_pyc and _compile_bytecode are the reviewed Pyc models. Wrong-function test: skipping _classify_pyc fails clause 3 for bad magic; passing all of data fails clause 4 (the difftest's loads checks its argument is data[16:]). Difftest slessgc on 3.15.2 with marshal replaced." },
  { id := "importsys-get-data", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["FileLoader.get_data"]
    statement := "For every str(), _io.open_code and _io.FileIO: FileLoader.get_data on an instance of SourceLoader, SourcelessFileLoader or ExtensionFileLoader reads _io.open_code(str(path)) (str()'s exception propagating); on any other FileLoader it reads _io.FileIO(path, 'r') on the path object itself without calling str()."
    source := "Lib/importlib/_bootstrap_external.py:923-930"
    status := .proven, prop := ``Ext.GetDataRules, thm := some ``Ext.getDataRules_proven
    notes := "Scope: open, read and close are one fallible step per branch. So a bytes path to a SourceFileLoader opens the file named \"b'...'\". Wrong-function test: open_code(path) without str() fails clause 2 for bytes; always open_code fails clause 3. Difftest getdata on 3.15.2: FileLoader, a plain FileLoader subclass and the three known classes, str/bytes/int paths and one whose __str__ raises, with _io replaced by readers that tag their result with the branch and argument." },
  { id := "importsys-loader-eq-hash", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["FileLoader.__init__", "FileLoader.__eq__", "FileLoader.__hash__", "ExtensionFileLoader.__init__", "ExtensionFileLoader.__eq__", "ExtensionFileLoader.__hash__"]
    statement := "__init__ sets name then path; __eq__ is False for different classes and otherwise compares __dict__, so two fresh loaders of one class are equal exactly when name == name' and path == path'; __hash__ reads self.name, hashes it, reads self.path, hashes it (each exception propagating in that order) and returns hash(name) ^ hash(path); for a hash that respects ==, equal fresh loaders hash equally."
    source := "Lib/importlib/_bootstrap_external.py:905-916, 1016-1025"
    status := .proven, prop := ``Ext.LoaderEqHashRules, thm := some ``Ext.loaderEqHashRules_proven
    notes := "Scope: classes by identity; values are Val (str, int, None, SimpleNamespace); ^ is Python's two's-complement xor (Ext.ixor). The method's result is compared, not builtins.hash(), which maps -1 to -2. Wrong-function test: comparing only names fails clause 2; ignoring the class fails clause 1; hash(name) + hash(path) fails clause 7. Difftest fleq (four classes) and flhash on 3.15.2." }
]

end PyLean.ImportSys
