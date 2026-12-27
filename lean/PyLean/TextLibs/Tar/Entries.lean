import PyLean.Registry
import PyLean.TextLibs.Tar.LawWrong

/-! Registry entries of the class TarFile of Lib/tarfile.py. -/

namespace PyLean.TextLibs.Taf
open PyLean.TextLibs.Tb (T)
def Small : Prop := ∀ (U F : Type) (W : FileW U F), CheckSpec (U := U) (F := F) check ∧ (DbgSpec W fun a => dbg W a.1 a.2) ∧ (CloseSpec W fun _ => close W) ∧ (EnterSpec (U := U) (F := F) fun _ => enter) ∧ ExitSpec W (exit W)
theorem small_proven : Small := fun _ _ _ => ⟨check_spec, dbg_spec, close_spec, enter_spec, exit_spec⟩
def Nexts : Prop := ∀ (U F : Type) (W : WalkW U F), NextSpec W (next W) ∧ LoadSpec W (load W)
theorem nexts_proven : Nexts := fun _ _ _ => ⟨next_spec, load_spec⟩
def Finds : Prop := ∀ (U F : Type) (W : WalkW U F), MembersSpec W (getmembers W) ∧ NamesSpec W (getnames W) ∧ (GetOneSpec W fun a => getOne W a.1 a.2.1 a.2.2.1 a.2.2.2) ∧ (GetmemberSpec W fun a => getmember W a.1 a.2) ∧ TargetSpec W fun a => linkTarget W a.1 a.2
theorem finds_proven : Finds := fun _ _ _ => ⟨members_spec, names_spec, getOne_spec, getmember_spec, target_spec⟩
def Iters : Prop := ∀ (U F : Type) (W : WalkW U F), IterSpec W fun a => iterStep W a.1 a.2
theorem iters_proven : Iters := fun _ _ _ => iter_spec
def IterOnce : Prop := (IterLaw fun W n => iterStep W n) ∧ Between
theorem iterOnce_proven : IterOnce := ⟨iter_law, between⟩
def Last : Prop := LastLaw fun W n => getmember W n
theorem last_proven : Last := last_law
def Inits : Prop := ∀ (U F : Type) (W : CompW U F), (InitSpec W fun a => construct W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) ∧ TaropenSpec W fun a => taropen W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
theorem inits_proven : Inits := fun _ _ _ => ⟨init_spec, taropen_spec⟩
def Comps : Prop := ∀ (U F : Type) (W : CompW U F), (GzSpec W fun a => gzopen W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) ∧ (Bz2Spec W fun a => bz2open W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) ∧ (XzSpec W fun a => xzopen W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) ∧ ZstSpec W fun a => zstopen W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
theorem comps_proven : Comps := fun _ _ _ => ⟨gz_spec, bz2_spec, xz_spec, zst_spec⟩
def Opens : Prop := ∀ (U F : Type) (W : CompW U F), OpenSpec W fun b a => openTar W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 b a.2.2.2.2.2
theorem opens_proven : Opens := fun _ _ _ => open_spec
def Modules : Prop := ∀ (U F : Type) (W : CompW U F), (IsTarSpec W fun a => isTarfile W a.1 a.2.1 a.2.2) ∧ ModuleAttrSpec W (moduleAttr W)
theorem modules_proven : Modules := fun _ _ _ => ⟨isTar_spec, moduleAttr_spec⟩
end PyLean.TextLibs.Taf

open PyLean PyLean.Registry
namespace PyLean.TextLibs

private def tfScope : String := "Python source, tested on CPython 3.15.2 by difftest/textlibs_tarfile.py on the real class (and a subclass of another name) with all attributes compared after each call. Files, the file system, the modules of the compressions, normpath, dirname, print to stderr and zlib are steps that may give any value of their type or raise. Exceptions are the class and the text; __cause__ and __context__ are not modelled. The class attributes tarinfo and fileobject are those of tarfile, names are str. A member is its attributes and an identity, a number that the archive gives in the order in which it makes them. The model bounds the number of headers that one call reads, and gives an error of its own when the bound is reached. "

def tafEntries : List Entry := [
  { id := "tarf-small", pyFile := "Lib/tarfile.py", pyFns := ["TarFile._check", "TarFile._dbg", "TarFile.close", "TarFile.__enter__", "TarFile.__exit__"]
    statement := "_check: a closed archive is OSError '<class> is closed'; then a mode that is given and of which the mode of the archive is no part is OSError 'bad operation for mode <repr>'; nothing changes. _dbg: one line on sys.stderr if the level is at most debug, else nothing. __enter__ is _check() and gives the archive itself. close: nothing if it is closed; else closed is set first; in mode a, w or x 1024 bytes 0 are written, the offset grows by 1024, and bytes 0 up to the next multiple of 10240 are written, which the offset does not count; then, also after an exception, the file is closed if the archive has opened it itself, and an exception of that takes the place of the first. __exit__: without an exception it is close; with one no end is written: an own file is closed, and only then closed is set, so it stays unset if the file raises."
    source := "Lib/tarfile.py:2186-2205, 3046-3053, 3105-3123", status := .proven
    prop := ``Taf.Small, thm := some ``Taf.small_proven
    notes := tfScope ++ "Of the three arguments of __exit__ only whether type is None is looked at. Wrong functions: check_wrong, enter_wrong, dbg_wrong, close_wrong, exit_wrong (Tar/ReadWrong.lean)." },
  { id := "tarf-next", pyFile := "Lib/tarfile.py", pyFns := ["TarFile.next", "TarFile._load"]
    statement := "next: _check('ra'); without the attribute firstmember an AttributeError; if firstmember is a member, that is given and it is None from then on. Else, if the file does not stand at the offset: at offset 0 the answer is None and nothing changes; otherwise the byte before the offset is read, and if there is none it is ReadError 'unexpected end of data'. Then the next header is read by fromtarfile. A block of zeros or a bad header is, with ignore_zeros, a line for _dbg of level 2 and 512 more for the offset, and the next is read; without it a block of zeros is the end. At offset 0 a bad or a truncated header is a ReadError with its text and no header at all is ReadError 'empty file'; later each of them is the end. A SubsequentHeaderError is always a ReadError with its text. Of any other Exception, a zlib.error is ReadError 'zlib error: <text>'; else, and if zlib cannot be imported, it goes on as it is. A member is put into members unless stream is set, and is given; at the end _loaded is set and the answer is None. _load: nothing for a stream; else next until it gives None, and _loaded is set."
    source := "Lib/tarfile.py:2930-2992, 3037-3044", status := .proven
    prop := ``Taf.Nexts, thm := some ``Taf.nexts_proven
    notes := tfScope ++ "What fromtarfile does is the mirrored body of tar-fromtarfile. Wrong functions: next_wrong, load_wrong (Tar/ReadWrong.lean)." },
  { id := "tarf-next-append", pyFile := "Lib/tarfile.py", pyFns := ["TarFile.next", "TarFile.__init__"]
    statement := "next on an archive that __init__ has just opened in mode 'a' does not raise an AttributeError. False: only mode 'r' sets firstmember, and _check lets the mode a through."
    source := "Lib/tarfile.py:1888-1891, 2930-2937", status := .refuted
    prop := ``Taf.NextAppend, thm := some ``Taf.Rw.nextAppend_refuted
    notes := "bugs/textlibs-tar-next-append.yaml. __iter__ has the same exception there if the archive is not loaded, which it is after __init__ in mode a, so only next shows it." },
  { id := "tarf-find", pyFile := "Lib/tarfile.py", pyFns := ["TarFile.getmembers", "TarFile.getnames", "TarFile._getmember", "TarFile.getmember", "TarFile._find_link_target"]
    statement := "getmembers: _check(), then _load if _loaded is not set; the answer is the list members itself. getnames: the names of these. _getmember: the last of these members with the name; if a member is given, the last before it, found by identity, or, if it is none of the archive, the last before the last member with the same offset, and ValueError with the member if there is none; with normalize normpath is asked for the name first and then for that of each member that is looked at; None if there is no such member. getmember: the last member with the name; if there is none and the name ends in '/', the last with the name without any '/' at its end; else KeyError 'filename <repr> not found'. _find_link_target: for a symbolic link dirname of its name and its linkname, with a '/' between them if none is empty, in the whole archive; for any other member its linkname before that member; both with normalize; else KeyError 'linkname <repr> not found'."
    source := "Lib/tarfile.py:2207-2234, 2997-3035, 3055-3072", status := .proven
    prop := ``Taf.Finds, thm := some ``Taf.finds_proven
    notes := tfScope ++ "Wrong functions: members_wrong, names_wrong, getOne_wrong, getmember_wrong, target_wrong (Tar/ReadWrong.lean)." },
  { id := "tarf-iter", pyFile := "Lib/tarfile.py", pyFns := ["TarFile.__iter__"]
    statement := "One step of the generator, for any state of the archive at that time. If _loaded is set at the first step: the items of the list members, one a step, as the list is then. Else, if firstmember is a member, the first item is what next gives (None too), and the place is 1; without the attribute it is an AttributeError. After that, or else from place 0: the item of members at the place if there is one; if not and _loaded is not set, what next gives, and if that is None _loaded is set and it ends; if _loaded is set it ends. After the end there is nothing more. Exceptions of next go on."
    source := "Lib/tarfile.py:3074-3103", status := .proven
    prop := ``Taf.Iters, thm := some ``Taf.iters_proven
    notes := tfScope ++ "The steps of several generators and calls of the other methods between them are in the difftest. A generator that has raised is ended; that is of Python and not in the model. Wrong functions: iter_wrong (Tar/ReadWrong.lean)." },
  { id := "tarf-iter-once", pyFile := "Lib/tarfile.py", pyFns := ["TarFile.__iter__", "TarFile.next", "TarFile._load", "TarFile.getmembers", "TarFile.getnames", "TarFile.getmember"]
    statement := "The steps of __iter__ give each member of the archive once, in order, and then the end, whatever is done to the archive before each step, as long as it only reads on: next, _load, getmembers, getnames, getmember and steps of other generators are proven to do only that, also when they raise. Assumed: the archive is open and no stream; its members are the first of a list L, all if it is loaded; firstmember is None, or the first of L and then in members; and next supplies L: it gives firstmember if that is a member, else the member of L behind those that the archive has and appends it, else None, and never raises."
    source := "Lib/tarfile.py:2207-2234, 2930-2992, 3037-3044, 3074-3103", status := .proven
    prop := ``Taf.IterOnce, thm := some ``Taf.iterOnce_proven
    notes := tfScope ++ "That next supplies the members of a real archive is an assumption here, tested by textlibs_laws.py --law tarf-iter, with real archives and calls of all the methods named. It leaves out an archive of nothing but a global header, on which next raises: gh-149578, fixed on main. The bound of the model for headers may be reached by the other methods, which then raise in the model; the law holds after that too. Wrong functions: iterLaw_wrong (Tar/LawWrong.lean)." },
  { id := "tarf-last", pyFile := "Lib/tarfile.py", pyFns := ["TarFile.getmember", "TarFile._getmember"]
    statement := "getmember gives the last member with the name: a member of it stands in members and none behind it has the name. If no member has the name and it ends in '/', the same for the name without any '/' at its end. If there is none again, it is a KeyError. The archive stays as it is. Assumed: the archive is open and loaded."
    source := "Lib/tarfile.py:2207-2218, 2997-3035", status := .proven
    prop := ``Taf.Last, thm := some ``Taf.last_proven
    notes := tfScope ++ "Direct test: textlibs_laws.py --law tarf-last. Wrong functions: lastLaw_wrong (Tar/LawWrong.lean)." },
  { id := "tarf-init", pyFile := "Lib/tarfile.py", pyFns := ["TarFile.__init__", "TarFile.taropen"]
    statement := "The class called with a name, a mode, a file and keywords. A keyword that __init__ does not know is a TypeError, a mode other than r, a, w and x a ValueError, before anything else. Without a file, or with one that is false, the name is opened with rb, r+b, wb or xb; in mode a a name that is not there is opened with wb and the mode is w. A file that is given is used, with its name if none is given and that is a str, and its mode, if it has one, as _mode. The name is made absolute, or None if it is empty. format, dereference, ignore_zeros, encoding, debug and errorlevel are the arguments, or those of the class for None; pax_headers is the argument only for the pax format, else empty; errors, copybufsize and stream are as given; the offset is what tell gives. Mode r: the first member is read by next and kept in firstmember. Mode a: the file goes to the offset, a member is read and put into members, until a block of zeros, and the file goes to the offset again; any other HeaderError is a ReadError with its text. Mode a, w or x: _loaded is set, and pax_headers that are not empty are written as a global header, whose length is added to the offset. Any exception of these closes an own file and goes on, and an exception of close takes its place; a file that is given is not closed; an own file stays open after an exception of abspath or tell. taropen: the same with another text of the ValueError for the mode."
    source := "Lib/tarfile.py:1816-1916, 2041-2047", status := .proven
    prop := ``Taf.Inits, thm := some ``Taf.inits_proven
    notes := tfScope ++ "The object after an exception of __init__ is not stated, as nobody but the traceback has it. A name that is bytes is not modelled. Wrong functions: init_wrong, taropen_wrong (Tar/OpenWrong.lean)." },
  { id := "tarf-compressed", pyFile := "Lib/tarfile.py", pyFns := ["TarFile.gzopen", "TarFile.bz2open", "TarFile.xzopen", "TarFile.zstopen"]
    statement := "The mode must be r, w or x, else ValueError; an ImportError of the module is a CompressionError. gzip gets the name, the mode with 'b', compresslevel (6), the file and mtime, and an OSError of it is ReadError 'not a gzip file' if a file is given and the mode is r; bz2 gets the file, if it is true, or the name, the mode and compresslevel (9); lzma these with preset; zstd these with level, options and zstd_dict. An exception of these three goes on. Then taropen is called on the new file with the other keywords, and _extfileobj is made False. An exception of it closes the new file, and an exception of that takes its place; then in mode r an OSError (gzip), OSError or EOFError (bz2), LZMAError or EOFError (xz), ZstdError or EOFError (zst) is a ReadError ('not a gzip file', 'not a bzip2 file', 'not an lzma file', 'not a zstd file'), and all others go on. zstopen does this for an Exception only: after a KeyboardInterrupt the new file stays open, unlike in the other three."
    source := "Lib/tarfile.py:2049-2171", status := .proven
    prop := ``Taf.Comps, thm := some ``Taf.comps_proven
    notes := tfScope ++ "The modules are replaced by steps in the difftest, so that bz2, which is missing in the build that was tested, is tested like the others, and not with real data. Wrong functions: gz_wrong, bz2_wrong, xz_wrong, zst_wrong (Tar/OpenWrong.lean)." },
  { id := "tarf-open", pyFile := "Lib/tarfile.py", pyFns := ["TarFile.open"]
    statement := "Without a name, or with an empty one, and without a file that is true: ValueError 'nothing to open'. Mode r or r:*: gz, bz2, xz, zst and tar are tried in this order, each with mode r; a file that is given is asked for its position before each and put there again after a ReadError or CompressionError; another exception goes on; after the last it is a ReadError with the names and texts of all. Another mode with ':' is cut at the first into a mode (r if empty) and a type (tar if empty), whose constructor is called; an unknown type is a CompressionError. Else one with '|' is cut in the same way; the mode must be r or w, the keyword compresslevel is refused but for gz and bz2, and preset but for xz, each with a ValueError; a _Stream is made with the bufsize, compresslevel (6), preset and mtime (None), and an archive on it with the other keywords; any exception closes the stream; then _extfileobj is False. Else a, w and x are for taropen, and anything else is ValueError 'undiscernible mode'."
    source := "Lib/tarfile.py:1931-2039", status := .proven
    prop := ``Taf.Opens, thm := some ``Taf.opens_proven
    notes := tfScope ++ "The constructors are the mirrored bodies of tarf-init and tarf-compressed; a _Stream is a step with its arguments, its methods are in the entries of tar-stream. Wrong functions: open_wrong (Tar/OpenWrong.lean)." },
  { id := "tarf-module", pyFile := "Lib/tarfile.py", pyFns := ["is_tarfile", "__getattr__"]
    statement := "is_tarfile: something with a read is asked for its position, opened by open with mode r, and put back there; anything else is opened by its name. The archive is closed, and the answer is True. A TarError of any class on the way makes it False, and then the file is not put back by is_tarfile itself; another exception, as the OSError of a missing name, goes on. __getattr__ of the module: 'version' gives a DeprecationWarning and '0.9.0'; any other name is an AttributeError with the module and the name, and no warning."
    source := "Lib/tarfile.py:3129-3145, 3249-3255", status := .proven
    prop := ``Taf.Modules, thm := some ``Taf.modules_proven
    notes := tfScope ++ "Wrong functions: isTar_wrong, moduleAttr_wrong (Tar/OpenWrong.lean)." }]
end PyLean.TextLibs
