import PyLean.Registry
import PyLean.TextLibs.Sh.Small
import PyLean.TextLibs.Sh.Laws
import PyLean.TextLibs.Sh.RmLaw
import PyLean.TextLibs.Sh.TreeWorld

/-! Registry entries of Lib/shutil.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.Registry
open PyLean.CoreLibs.Cli (Tries)
namespace Sh
def FastCopy : Prop := ∀ (U O : Type) (W : World U O),
  (Only (fun a s R => FcopyfileIs W a s (Ret R) (Err R)) fun a => fcopyfile W a.1 a.2.1 a.2.2) ∧
  (Only (fun a s R => BlocksizeIs W a s (Ret R) (Err R)) (blocksize W)) ∧
  (∀ (n : Nat), Only (fun a s R => CopyRangeIs W n a s (Ret R) (Err R)) fun a => copyRange W n a.1 a.2) ∧
  (∀ (n : Nat), Only (fun a s R => SendfileIs W n a s (Ret R) (Err R)) fun a => sendfile W n a.1 a.2) ∧
  (∀ (n : Nat), Only (fun a s R => ReadintoIs W n a s (Ret R) (Err R)) fun a => readintoCopy W n a.1 a.2.1 a.2.2) ∧
  (∀ (n : Nat), Only (fun a s R => CopyfileobjIs W n a s (Ret R) (Err R)) fun a => copyfileobj W n a.1 a.2.1 a.2.2)
theorem fastCopy_proven : FastCopy := fun U O W => ⟨fcopyfile_only W, blocksize_only W, fun n => copyRange_only W n, fun n => sendfile_only W n, fun n => readinto_only W n, fun n => copyfileobj_only W n⟩
def CopyFile : Prop := ∀ (U O : Type) (W : World U O),
  (Only (fun a s R => SamefileIs W a s (Ret R) (Err R)) fun a => samefile W a.1 a.2) ∧
  (Only (fun a s R => EntryIs W "_.stat()" "os.stat(_)" a s (Ret R) (Err R)) (stat_ W)) ∧
  (Only (fun a s R => EntryIs W "_.is_symlink()" "os.path.islink(_)" a s (Ret R) (Err R)) (islink_ W)) ∧
  (Only (fun a s R => CopyfileIs W a s (Ret R) (Err R)) fun a => copyfile W a.1 a.2.1 a.2.2)
theorem copyFile_proven : CopyFile := fun U O W => ⟨samefile_only W, stat_only W, islink_only W, copyfile_only W⟩
def Modes : Prop := ∀ (U O : Type) (W : World U O),
  (Only (fun a s R => CopymodeIs W a s (Ret R) (Err R)) fun a => copymode W a.1 a.2.1 a.2.2) ∧
  (Only (fun a s R => CopyxattrIs W a s (Ret R) (Err R)) fun a => copyxattr W a.1 a.2.1 a.2.2) ∧
  (Only (fun a s R => NoxattrIs a s (Ret R) (Err R)) fun a => noxattr (U := U) (O := O) a.1 a.2) ∧
  (Only (fun a s R => CopystatIs W a s (Ret R) (Err R)) fun a => copystat W a.1 a.2.1 a.2.2)
theorem modes_proven : Modes := fun U O W => ⟨copymode_only W, copyxattr_only W, noxattr_only (U := U) (O := O), copystat_only W⟩
def CopyOne : Prop := ∀ (U O : Type) (W : World U O),
  (Only (fun a s R => CopyIs W a s (Ret R) (Err R)) fun a => copy W a.1 a.2.1 a.2.2) ∧
  (Only (fun a s R => Copy2Is W a s (Ret R) (Err R)) fun a => copy2 W a.1 a.2.1 a.2.2) ∧
  (Only (fun a s R => IgnoredIs W a s (Ret R) (Err R)) fun a => ignored W a.1 a.2.1 a.2.2) ∧
  (Only (fun a s R => PatternsIs W a s (Ret R) (Err R)) (ignorePatterns W))
theorem copyOne_proven : CopyOne := fun U O W => ⟨copy_only W, copy2_only W, ignored_only W, patterns_only W⟩
def CopyTree : Prop := ∀ (U O : Type) (W : World U O),
  (Only (fun a s R => Copytree_Is W a s (Ret R) (Err R)) fun a => copytree_ W a.1 a.2.1 a.2.2.1 a.2.2.2) ∧
  (Only (fun a s R => CopytreeIs W a s (Ret R) (Err R)) fun a => copytree W a.1 a.2.1 a.2.2)
theorem copyTree_proven : CopyTree := fun U O W => ⟨copytree__only W, copytree_only W⟩
def RmTree : Prop := ∀ (U O : Type) (W : World U O),
  (Only (fun a s R => IslinkNtIs W a s (Ret R) (Err R)) (islinkNt W)) ∧
  (Only (fun a s R => IslinkStIs W a s (Ret R) (Err R)) (islinkSt W)) ∧
  (Only (fun a s R => WalkErrorIs W a s (Ret R) (Err R)) fun a => walkError W a.1 a.2) ∧
  (∀ (n : Nat), Only (fun a s R => UnsafeIs W n a s (Ret R) (Err R)) fun a => rmtreeUnsafe W n a.1 a.2.1 a.2.2) ∧
  (Only (fun a s R => StepIs W a s (Ret R) (Err R)) (step W)) ∧
  (∀ (n : Nat), Only (fun a s R => SafeIs W n a s (Ret R) (Err R)) fun a => rmtreeSafe W n a.1 a.2.1 a.2.2) ∧
  (Only (fun a s R => RmtreeIs W a s (Ret R) (Err R)) fun a => rmtree W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) ∧
  (Only (fun a s R => RaiseIs W a s (Ret R) (Err R)) fun _ => onexcRaise W) ∧
  (Only (fun a s R => OldIs W a s (Ret R) (Err R)) fun a => onexcOld W a.1 a.2) ∧
  (Only (fun a s R => NewIs W a s (Ret R) (Err R)) fun a => onexcNew W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
theorem rmTree_proven : RmTree := fun U O W => ⟨islinkNt_only W, islinkSt_only W, walkError_only W, fun n => unsafe_only W n, step_only W, fun n => safe_only W n, rmtree_only W, raise_only W, old_only W, new_only W⟩
def Move : Prop := ∀ (U O : Type) (W : World U O),
  (Only (fun a s R => BasenameIs W a s (Ret R) (Err R)) (basename W)) ∧
  (Only (fun a s R => MoveIs W a s (Ret R) (Err R)) fun a => move W a.1 a.2.1 a.2.2) ∧
  (Only (fun a s R => DestinsrcIs W a s (Ret R) (Err R)) fun a => destinsrc W a.1 a.2) ∧
  (Only (fun a s R => ImmutableIs W a s (Ret R) (Err R)) (isImmutable W))
theorem move_proven : Move := fun U O W => ⟨basename_only W, move_only W, destinsrc_only W, immutable_only W⟩
def MakeArchive : Prop := ∀ (U O : Type) (W : World U O),
  (Only (fun a s R => IdIs W "from grp import getgrnam" "getgrnam(_)" a s (Ret R) (Err R)) (getGid W)) ∧
  (Only (fun a s R => IdIs W "from pwd import getpwnam" "getpwnam(_)" a s (Ret R) (Err R)) (getUid W)) ∧
  (Only (fun a s R => OwnerIs W a s (Ret R) (Err R)) fun a => setOwner W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) ∧
  (Only (fun a s R => TarballIs W a s (Ret R) (Err R)) fun a => makeTarball W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) ∧
  (∀ (n : Nat), Only (fun a s R => ZipfileIs W n a s (Ret R) (Err R)) fun a => makeZipfile W n a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) ∧
  (∀ (key : O → T), Only (fun _ s R => FormatsIs W key "_ARCHIVE_FORMATS" [2] s (Ret R) (Err R)) fun (_ : Unit) => getArchiveFormats W key) ∧
  (Only (fun a s R => RegisterIs W a s (Ret R) (Err R)) fun a => registerArchive W a.1 a.2.1 a.2.2.1 a.2.2.2) ∧
  (Only (fun a s R => OneIs W "del _ARCHIVE_FORMATS[_]" a s (Ret R) (Err R)) (unregisterArchive W)) ∧
  (Only (fun a s R => ArchiveIs W a s (Ret R) (Err R)) fun a => makeArchive W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2)
theorem makeArchive_proven : MakeArchive := fun U O W => ⟨getGid_only W, getUid_only W, owner_only W, tarball_only W, fun n => zipfile_only W n, fun key => archiveFormats_only W key, register_only W, unregister_only W, archive_only W⟩
def Unpack : Prop := ∀ (U O : Type) (W : World U O),
  (∀ (key : O → T), Only (fun _ s R => FormatsIs W key "_UNPACK_FORMATS" [0, 3] s (Ret R) (Err R)) fun (_ : Unit) => getUnpackFormats W key) ∧
  (Only (fun a s R => CheckIs W a s (Ret R) (Err R)) fun a => checkUnpack W a.1 a.2) ∧
  (Only (fun a s R => RegisterUnpackIs W a s (Ret R) (Err R)) fun a => registerUnpack W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) ∧
  (Only (fun a s R => OneIs W "del _UNPACK_FORMATS[_]" a s (Ret R) (Err R)) (unregisterUnpack W)) ∧
  (Only (fun a s R => EnsureIs W a s (Ret R) (Err R)) (ensureDirectory W)) ∧
  (Only (fun a s R => UnzipIs W a s (Ret R) (Err R)) fun a => unpackZip W a.1 a.2) ∧
  (Only (fun a s R => UntarIs W a s (Ret R) (Err R)) fun a => unpackTar W a.1 a.2.1 a.2.2) ∧
  (Only (fun a s R => FindIs W a s (Ret R) (Err R)) (findFormat W)) ∧
  (Only (fun a s R => UnpackIs W a s (Ret R) (Err R)) fun a => unpackArchive W a.1 a.2.1 a.2.2.1 a.2.2.2)
theorem unpack_proven : Unpack := fun U O W => ⟨fun key => unpackFormats_only W key, check_only W, registerUnpack_only W, unregisterUnpack_only W, ensure_only W, unzip_only W, untar_only W, find_only W, unpack_only W⟩
def System : Prop := ∀ (U O : Type) (W : World U O),
  (Only (fun a s R => UsageIs W a s (Ret R) (Err R)) (diskUsage W)) ∧
  (Only (fun a s R => ChownIs W a s (Ret R) (Err R)) fun a => chown W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) ∧
  (Only (fun a s R => TerminalIs W a s (Ret R) (Err R)) (getTerminalSize W)) ∧
  (Only (fun a s R => AccessIs W a s (Ret R) (Err R)) fun a => accessCheck W a.1 a.2) ∧
  (Only (fun a s R => CurdirIs W a s (Ret R) (Err R)) fun a => needsCurdir W a.1 a.2) ∧
  (Only (fun a s R => WhichIs W a s (Ret R) (Err R)) fun a => which W a.1 a.2.1 a.2.2) ∧
  (Only (fun a s R => GetattrIs W a s (Ret R) (Err R)) (moduleGetattr W))
theorem system_proven : System := fun U O W => ⟨usage_only W, chown_only W, terminal_only W, access_only W, curdir_only W, which_only W, getattr_only W⟩
def LawCopy : Prop :=
  (∀ (U O : Type) (W : World U O) (src dst r w : O) (data : O → T) (rest : U → List T) (got : U → T), Streams W src dst r w data rest got → ∀ (length : Option O) (n : Nat) (s : U), (∀ p ∈ rest s, p ≠ []) → (rest s).length < n →
    ∃ s', copyfileobj W n src dst length s = (.ok (), s') ∧ got s' = got s ++ (rest s).flatten) ∧
  ∀ (U O : Type) (W : World U O) (src dst a b : O) (file : T) (got : U → T), Sends W src dst a b file got → ∀ (n : Nat) (s : U), file.length < n → ∃ s', sendfile W n src dst s = (.ok (), s') ∧ got s' = got s ++ file
theorem lawCopy_proven : LawCopy := ⟨fun _ _ W src dst r w data rest got h => copyfileobj_all W src dst r w data rest got h, fun _ _ W src dst a b file got h => sendfile_all W src dst a b file got h⟩
def LawTree : Prop :=
  (∀ (U O : Type) (copy yes no : O) (S : O → Tree → Prop) (E : O → Nat → Tree → Prop) (D : O → Path → Prop) (L : O → Nat → Prop) (view : U → Path → Option Node) (W : Nat → World U O) (none dangling : O), (∀ n, Files (W n) copy yes no S E D L view) →
    (∀ n, (W n).isNone none = true) → (∀ n a b s, (W (n + 1)).call "copytree(_, _, _, _, _, _, _)" [a, b, yes, none, copy, dangling, no] s = copytree (W n) a b ⟨yes, none, copy, dangling, no⟩ s) →
    ∀ (n : Nat) (l : List (Nat × Tree)), Fits (n + 1) (.dir l) → ∀ x b p s, S x (.dir l) → D b p → (∀ q, p <+: q → view s q = Option.none) →
    ∃ s', copytree (W n) x b ⟨yes, none, copy, dangling, no⟩ s = (.ok b, s') ∧ view s' = graft (view s) p (.dir l)) ∧
  ∀ (n : Nat) (l : List (Nat × Tree)), Fits (n + 1) (.dir l) → ∀ (p : Path) (v : View), (∀ q, p <+: q → v q = none) →
    copytree (world n) (.src (.dir l)) (.path p) ⟨.yes, .none, .copy, .no, .no⟩ v = (.ok (.path p), graft v p (.dir l))
theorem lawTree_proven : LawTree := ⟨fun _ _ _ _ _ _ _ _ _ _ W none dangling F hn again => copytree_equal W none dangling F hn again, world_copies⟩
def LawRemove : Prop :=
  ∀ (U O : Type) (W : World U O) (path fd onexc : O) (Own : O → Prop) (Safe : U → Prop), (∀ s, Safe s → Safe (W.test "isinstance(_, bytes)" [path] s).2) →
    (∀ p, p = path ∨ Gave W "os.fsdecode(_)" [path] p → InTree W p fd Own Safe) → ∀ (n : Nat) (s : U), Safe s → Safe (rmtreeSafe W n path fd onexc s).2
theorem lawRemove_proven : LawRemove := fun _ _ _ path fd onexc Own Safe hs T => rmtree_stays path fd onexc Own Safe hs T
def LawMove : Prop :=
  ∀ (U O : Type) (W : World U O) (src dst : O) (copy : Option O) (Intact Done : U → Prop), Moves W src (copy.getD (W.glob "copy2")) Intact Done → ∀ s, Intact s → Tries (move W src dst copy s) (fun _ s' => Done s') fun _ s' => Intact s' ∨ Done s'
theorem lawMove_proven : LawMove := fun _ _ W src dst copy I D h s hs => move_keeps W src dst copy I D h s hs
def LawWhich : Prop :=
  ∀ (U O : Type) (W : World U O) (cmd mode path dir name pr : O) (bytes : Bool) (dirs files : List O) (norm : O → O) (join : O → O → O) (good : O → Bool) (s : U), Fixed W mode norm join good s →
    W.test "isinstance(_, bytes)" [cmd] s = (.ok bytes, s) → W.call "os.path.split(_)" [cmd] s = (.ok pr, s) → W.pair pr s = (.ok (dir, name), s) → dirsOf W bytes dir name mode path s = (.ok (some dirs), s) → filesOf W bytes name mode s = (.ok files, s) →
    which W cmd mode path s = (.ok (((dirs.flatMap fun d => files.map (join d)).find? good).getD W.none), s)
theorem lawWhich_proven : LawWhich := fun _ _ W cmd mode path dir name pr bytes dirs files norm join good s h h1 h2 h3 h4 h5 => which_first W cmd mode path dir name pr bytes dirs files norm join good s h h1 h2 h3 h4 h5
def LawFormats : Prop :=
  ∀ (O : Type) (key : O → T) (l : List (O × O)), (sortBy key l).Perm l ∧ (sortBy key l).Pairwise fun a b => key a.1 ≤ key b.1
theorem lawFormats_proven : LawFormats := fun _ key l => sorted_formats key l
end Sh

def shScope : String := "TextLibs/Sh/Copy.lean, Tree.lean and Arch.lean mirror the file. Calls of os, stat, files, tarfile, zipfile, pwd, grp, fnmatch and of given functions, attributes, truth, str() and operators of objects are steps, named by their source text: each gives any object or raises any object, and may change everything outside. The wrong functions, bodies with a step left out, changed or in another place, are refuted in WrongCopy.lean, WrongTree.lean, WrongArch.lean and Small.lean. Limits: a loop that goes on for ever has no outcome; a list that a body goes through is read at once, so a change of it during the loop is not seen; errno numbers are those of Linux; names of formats, extensions and names of extra arguments are texts, so one that cannot be hashed is outside; an object in a message is formatted by str(), so a tuple as the right side of % is outside; a function gets all of its arguments, and the defaults of the signatures are not in the statements (the difftest fills them in for some functions); a call with the same keyword twice is a step like others. Difftest: difftest/textlibs_shutil.py runs the code of the functions with every step recorded. "

def shEntries : List Entry := [
  { id := "sh-fast-copy", pyFile := "Lib/shutil.py", pyFns := ["_fastcopy_fcopyfile", "_determine_linux_fastcopy_blocksize", "_fastcopy_copy_file_range", "_fastcopy_sendfile", "_copyfileobj_readinto", "copyfileobj"]
    statement := "Each function does these steps in this order, with this outcome, and is the only one that does. _fastcopy_fcopyfile: One call of `_fcopyfile`. An OSError with EINVAL or ENOTSUP becomes _GiveupOnFastCopy, any other goes on; both with the names of the files. Its parts, in their order: The descriptor of the source, then that of the target; an Exception of one is the argument of _GiveupOnFastCopy. The error gets the names of both files. _determine_linux_fastcopy_blocksize: The size of the file, at least 2 ^ 23; 2 ^ 27 if fstat raises OSError; on a machine of 32 bits at most 2 ^ 30. _fastcopy_copy_file_range: Copies of blocks until one of 0 bytes, each at the offset of all bytes so far. If the very first gives 0: _GiveupOnFastCopy without arguments. Its parts, in their order: ENOSPC goes on. Else, if nothing has been copied and the target is still at its beginning, _GiveupOnFastCopy; else the error goes on. _fastcopy_sendfile: Blocks are sent until one of 0 bytes, each from the offset of all bytes so far. ENOTSOCK gives up, and `sendfile` is not tried again by the module. _copyfileobj_readinto: A buffer of `length` bytes is filled and written, the whole of it while it is full; the first part of it, with what was read, if it is not, and that is the end, as is a false count. The buffer and the part are released in any case. copyfileobj: `read` and `write` are looked up once. What `read(length)` gives is written as it is, until it is false; the length is 256 KiB for a false one."
    source := "Lib/shutil.py:98-116, 118-135, 137-176, 178-227, 229-247, 249-257", status := .proven
    prop := ``Sh.FastCopy, thm := some ``Sh.fastCopy_proven
    notes := shScope ++ "Wrong functions: fastcopyFcopyfile_wrong1 to fastcopyFcopyfile_wrong4, determineLinuxFastcopyBlocksize_wrong1 to determineLinuxFastcopyBlocksize_wrong4, fastcopyCopyFileRange_wrong1 to fastcopyCopyFileRange_wrong4, fastcopySendfile_wrong1 to fastcopySendfile_wrong4, copyfileobjReadinto_wrong1 to copyfileobjReadinto_wrong4, copyfileobj_wrong1 to copyfileobj_wrong3." },
  { id := "sh-copyfile", pyFile := "Lib/shutil.py", pyFns := ["_samefile", "_stat", "_islink", "copyfile"]
    statement := "Each function does these steps in this order, with this outcome, and is the only one that does. _samefile: A DirEntry is compared by its own `stat()` with that of the target, and other paths by `os.path.samefile`; an OSError is False. Where `os.path` has neither, the names are compared, made absolute and in the normal case. _stat: The method of a DirEntry, the function of `os` for any other path. _islink: The method is_symlink of a DirEntry, os.path.islink for any other path. copyfile: SameFileError for the same file, then a named pipe as the source or the target. A link that is not followed is made again. Else the source is opened, then the target, and the data copied; both are closed in any case. An IsADirectoryError of the inner part is FileNotFoundError if there is no target. The target is given back. Its parts, in their order: A path whose `_stat` raises OSError passes; a named pipe is a SpecialFileError with the path; on Windows the size of the source is kept. The fast copies in this order: `_fcopyfile` where it is there; else `copy_file_range` and then `sendfile`, those that are in use; else on Windows `readinto` for a size over 0. `copyfileobj` if there is none, or if all of them give up."
    source := "Lib/shutil.py:259-275, 277-278, 280-281, 283-353", status := .proven
    prop := ``Sh.CopyFile, thm := some ``Sh.copyFile_proven
    notes := shScope ++ "Wrong functions: samefile_wrong1 to samefile_wrong4, stat_wrong1 to stat_wrong3, islink_wrong1 to islink_wrong3, copyfile_wrong1 to copyfile_wrong8." },
  { id := "sh-modes", pyFile := "Lib/shutil.py", pyFns := ["copymode", "_copyxattr", "copystat"]
    statement := "Each function does these steps in this order, with this outcome, and is the only one that does. copymode: The permission bits of the source for the target. For two links that are not followed, those of the links, by `lchmod`, or nothing where that is not there. Its parts, in their order: Whether links are not followed and both paths are links; the target is asked for only after the source. _copyxattr with os.listxattr: Each attribute of the source is read and set at the target. Nothing without attributes (ENOTSUP, ENODATA, EINVAL); an attribute that cannot be copied (also EPERM, EACCES) is left out. Its parts, in their order: An OSError goes on, but for these numbers. _copyxattr without os.listxattr: None, whatever the arguments are. copystat: The times, the extended attributes, the permission bits and, where there are any, the flags, in this order, all after one `stat` of the source. Links are not followed if that is asked for and both are links; then only functions that support it are called. A NotImplementedError of `chmod` and an OSError with EOPNOTSUPP of `chflags` are dropped. Its parts, in their order: The function of `os`, or `_nop` if there is none, or if links are not followed and it does not support that."
    source := "Lib/shutil.py:355-379, 382-404, 406-407, 409-473", status := .proven
    prop := ``Sh.Modes, thm := some ``Sh.modes_proven
    notes := shScope ++ "The body of the second _copyxattr is constant. Wrong functions: copymode_wrong1 to copymode_wrong4, copyxattr_wrong1 to copyxattr_wrong4, copyxattrNone_wrong1 to copyxattrNone_wrong2, copystat_wrong1 to copystat_wrong5." },
  { id := "sh-copy", pyFile := "Lib/shutil.py", pyFns := ["copy", "copy2", "ignore_patterns"]
    statement := "Each function does these steps in this order, with this outcome, and is the only one that does. copy: `copyfile`, then the step for the mode, or for all of `stat`, with the same target, which is given back. Its parts, in their order: For a directory the name of the source in it. copy2: `CopyFile2` with the flags, where `_winapi` has it. The old code does it instead if that raises OSError for a link that is not followed without the privilege, or for access that is denied. _ignore_patterns, nested in ignore_patterns: The set of the names that `fnmatch.filter` gives for one of the patterns; `path` is not looked at. ignore_patterns: A function, and nothing is done yet."
    source := "Lib/shutil.py:475-491, 493-531, 533-543", status := .proven
    prop := ``Sh.CopyOne, thm := some ``Sh.copyOne_proven
    notes := shScope ++ "ignored_only is the function that ignore_patterns gives. Wrong functions: copy_wrong1 to copy_wrong3, copy2_wrong1 to copy2_wrong4, ignored_wrong1 to ignored_wrong3, ignorePatterns_wrong1 to ignorePatterns_wrong3." },
  { id := "sh-copytree", pyFile := "Lib/shutil.py", pyFns := ["_copytree", "copytree"]
    statement := "Each function does these steps in this order, with this outcome, and is the only one that does. _copytree: `ignore` gets the path of the source and all names. The target is made, then each entry copied, with the entry itself as the source if the copy function is `copy2` or `copy`; then the stat of the directory is copied, and an OSError of that is one more error unless it is one of Windows. With errors, Error with the list of them; else the target. Its parts, in their order: One entry. A symlink (on Windows not a junction): with `symlinks` the same link is made at the target and the stat copied without following; else one whose target does not exist is left out if that is asked for. Any other, and what is no link: a directory goes to a nested `copytree` with the same options, all else to the copy function. An entry whose name is in what `ignore` gave is left out. Of an Error the reasons in its first argument are added to the errors, of another OSError one with both names and its text; other exceptions end the copy. copytree: The entries are read, the directory closed, and all goes to `_copytree`."
    source := "Lib/shutil.py:545-609, 611-657", status := .proven
    prop := ``Sh.CopyTree, thm := some ``Sh.copyTree_proven
    notes := shScope ++ "Two known defects are in the statement as they are: if copy_function raises an Error whose first argument is a str (SameFileError, for one), its characters become the list of errors (gh-102931, open); whether a link dangles is asked of its text from the working directory (gh-91205 and gh-156210, open). Wrong functions: copytree__wrong1 to copytree__wrong7, copytree_wrong1 to copytree_wrong3." },
  { id := "sh-rmtree", pyFile := "Lib/shutil.py", pyFns := ["_rmtree_islink", "_rmtree_unsafe", "_rmtree_safe_fd_step", "_rmtree_safe_fd", "rmtree"]
    statement := "Each function does these steps in this order, with this outcome, and is the only one that does. _rmtree_islink where stat results have file attributes: S_ISLNK of the mode if that is true, else the masked attributes if they are false, else whether the tag is that of a mount point. _rmtree_islink elsewhere: S_ISLNK of the mode. onerror, nested in _rmtree_unsafe: An error of `os.walk` goes to `onexc` with its own file name, but for a FileNotFoundError. _rmtree_unsafe: NotImplementedError with a `dir_fd`. A path that cannot be examined, and a link, go to `onexc` and that is the end. Else `os.walk` gives the directories from the bottom up; in each first the directories are removed, then the files; last the path itself. Its parts, in their order: One path is removed; what is gone already is passed over; any other OSError goes to `onexc`, and if that returns, the work goes on. _rmtree_safe_fd_step: One item is taken off the stack. The descriptor is closed, the directory removed, or it is opened as in the parts. An OSError gets the path as its file name and goes to `onexc` with the function that raised it, the entry and the descriptor of the parent (None for a close); but a FileNotFoundError does so only for the first path or for a close. Its parts, in their order: One entry of an open directory. A directory (links are not followed) goes on the stack, to be opened from this descriptor; what is gone already is passed over. All else is unlinked by its name and this descriptor; an error of that goes to `onexc`, but for a FileNotFoundError. A directory: its stat (for the first path `lstat`, else what the entry knows), then it is opened. If what is open is not the same file, OSError; else its removal goes on the stack. In both cases the closing of the descriptor goes on the stack, above that. Then its entries are read and gone through. The variable `func` has the name of what is done. _rmtree_safe_fd: A path of bytes is decoded. Then steps, from a stack with only this path, until the stack is empty. At the end, also after an exception, the descriptors that are left are closed, the last one first. Its parts, in their order: A descriptor that is still on the stack is closed, an OSError of that goes to `onexc`; the other items are dropped. rmtree: Which `onexc` the implementation gets: one that does nothing with `ignore_errors`; the given one, without its further arguments unless they are asked for; else one that calls `onerror`; else one that raises. onexc of rmtree, the one that raises: The exception that is being handled again; RuntimeError if there is none. onexc of rmtree with onerror: `onerror(func, path, (type(exc), exc, exc.__traceback__))`, three times None for no exception; ValueError for another number of arguments. onexc of rmtree with onexc: `onexc(func, path, err)`; the other arguments are dropped."
    source := "Lib/shutil.py:660-663, 665-666, 669-711, 733-803, 714-731, 811-859", status := .proven
    prop := ``Sh.RmTree, thm := some ``Sh.rmTree_proven
    notes := shScope ++ "walkError_only is the nested onerror of _rmtree_unsafe; raise_only, old_only and new_only are the nested functions onexc of rmtree. Wrong functions: islinkNt_wrong1 to islinkNt_wrong3, islinkSt_wrong1 to islinkSt_wrong3, onerror_wrong1 to onerror_wrong3, rmtreeUnsafe_wrong1 to rmtreeUnsafe_wrong6, step_wrong2 to step_wrong4, rmtreeSafeFd_wrong1 to rmtreeSafeFd_wrong6, rmtree_wrong1 to rmtree_wrong5, onexcRaise_wrong1 to onexcRaise_wrong3, onexcOld_wrong1 to onexcOld_wrong4, onexcNew_wrong1 to onexcNew_wrong3." },
  { id := "sh-move", pyFile := "Lib/shutil.py", pyFns := ["_basename", "move", "_destinsrc", "_is_immutable"]
    statement := "Each function does these steps in this order, with this outcome, and is the only one that does. _basename: `basename` of the path without the separators at its end; `altsep` is one too if there is one. move: Into a directory the target is the name of the source in it, and Error if that exists; but if the directory is the source itself and no link, only `rename`, and None. The source is renamed; if that raises OSError it is copied as in the parts. The real target is given back. Its parts, in their order: What cannot be renamed: a link is made again and the old one unlinked. A directory is copied with its links, then removed; but Error if the target is in the source, and PermissionError if the source is immutable, or on macOS not writable and not empty. All else is copied by the copy function and then unlinked. An exception of a copy goes on, so nothing is removed then. _destinsrc: Both real paths get a separator at their end if they have none, then whether the target starts with the source. _is_immutable: Whether the stat has flags and they are one of the two; an equal object that is the same one is not compared."
    source := "Lib/shutil.py:865-881, 883-951, 953-960, 962-965", status := .proven
    prop := ``Sh.Move, thm := some ``Sh.move_proven
    notes := shScope ++ "Wrong functions: basename_wrong1 to basename_wrong3, move_wrong1 to move_wrong8, destinsrc_wrong1 to destinsrc_wrong3, isImmutable_wrong1 to isImmutable_wrong3." },
  { id := "sh-make-archive", pyFile := "Lib/shutil.py", pyFns := ["_get_gid", "_get_uid", "_make_tarball", "_make_zipfile", "get_archive_formats", "register_archive_format", "unregister_archive_format", "make_archive"]
    statement := "Each function does these steps in this order, with this outcome, and is the only one that does. _get_gid: None for None, where the module is missing and for a name that is not known (KeyError); else the third field of what is found, unless that is None. _get_uid: As _get_gid, with pwd and getpwnam. _set_uid_gid, nested in _make_tarball: `gid` and `gname`, then `uid` and `uname`, each pair only for a number that is not None; the same object is given back. Its parts, in their order: A line for the logger, if there is one. The directory of the archive is made if it has a name and is not there; in a dry run this is only logged. The compression: none for None; each name only where its module is there; else ValueError with the text of the name. _make_tarball: `base_name.tar` with the extension of the compression. Its directory is made; then, but not in a dry run, the tar file is opened, the tree added (from `root_dir`, if there is one, under the name `base_dir`) with the filter that sets the owner, and the file closed in any case. With a root the name is given back absolute. _make_zipfile: `base_name.zip`; its directory is made; then, but not in a dry run, the zip file is opened, deflated, gets the tree itself, if its name is not `.`, and all of the walk, and is closed in any case. Its parts, in their order: The directories in their order, then the files, those that are regular; each under its path in the archive. A directory of the walk, with its path from `root_dir`. get_archive_formats: For each format its name and description, in the order of the names. register_archive_format: TypeError if the function cannot be called, if the extra arguments are no tuple or list, or if one of them is no tuple or list of two; else the entry (function, extra arguments, description). unregister_archive_format: One step, None after it. make_archive: ValueError for a format that is not known. The function of the format is called with the name, the directory (`.` for None) and the arguments, those of the format last. A root must be a directory, or NotADirectoryError; it goes to a function that supports it as `root_dir`, else the archive gets an absolute name and the working directory is changed to the root, but not in a dry run, and in any case changed back after the call. Its parts, in their order: The keyword arguments with those of a list of pairs: a new name at the end, one that is there with the new value."
    source := "Lib/shutil.py:967-983, 985-1001, 1003-1073, 1075-1130, 1161-1169, 1171-1190, 1192-1193, 1195-1259", status := .proven
    prop := ``Sh.MakeArchive, thm := some ``Sh.makeArchive_proven
    notes := shScope ++ "owner_only is the nested _set_uid_gid of _make_tarball. Wrong functions: getGid_wrong1 to getGid_wrong4, getUid_wrong1 to getUid_wrong4, setUidGid_wrong1 to setUidGid_wrong3, makeTarball_wrong1 to makeTarball_wrong5, makeZipfile_wrong1 to makeZipfile_wrong5, getArchiveFormats_wrong1 to getArchiveFormats_wrong3, registerArchiveFormat_wrong1 to registerArchiveFormat_wrong5, unregisterArchiveFormat_wrong1 to unregisterArchiveFormat_wrong3, makeArchive_wrong1 to makeArchive_wrong6." },
  { id := "sh-unpack", pyFile := "Lib/shutil.py", pyFns := ["get_unpack_formats", "_check_unpack_options", "register_unpack_format", "unregister_unpack_format", "_ensure_directory", "_unpack_zipfile", "_unpack_tarfile", "_find_unpack_format", "unpack_archive"]
    statement := "Each function does these steps in this order, with this outcome, and is the only one that does. get_unpack_formats: For each format its name, extensions and description, in the order of the names. _check_unpack_options: RegistryError for an extension that is registered already, with the format that has it (the last one); TypeError if the function cannot be called. The extra arguments are not looked at. register_unpack_format: After the check the entry (extensions, function, extra arguments, description). unregister_unpack_format: One step, None after it. _ensure_directory: The directory of the path is made if it is none. _unpack_zipfile: ReadError for what is no zip file; else it is opened, told to ignore invalid names, unpacked, and closed in any case. _unpack_tarfile: ReadError if `tarfile.open` raises TarError; else all is unpacked with the filter, None too, and the file is closed in any case. _find_unpack_format: The first format, in the order of the registry, with an extension that the name ends with, or None; nothing is asked after it. unpack_archive: The working directory for None. ValueError for a format that is not known; without a format ReadError if none is found for the name. The function of the format is called with the file, the directory and the arguments of the format, with `filter` if it is not None."
    source := "Lib/shutil.py:1262-1271, 1273-1288, 1291-1311, 1313-1315, 1317-1321, 1323-1333, 1335-1347, 1375-1380, 1382-1428", status := .proven
    prop := ``Sh.Unpack, thm := some ``Sh.unpack_proven
    notes := shScope ++ "Wrong functions: getUnpackFormats_wrong1 to getUnpackFormats_wrong3, checkUnpackOptions_wrong1 to checkUnpackOptions_wrong4, registerUnpackFormat_wrong1 to registerUnpackFormat_wrong3, unregisterUnpackFormat_wrong1 to unregisterUnpackFormat_wrong3, ensureDirectory_wrong1 to ensureDirectory_wrong3, unpackZipfile_wrong1 to unpackZipfile_wrong4, unpackTarfile_wrong1 to unpackTarfile_wrong4, findUnpackFormat_wrong1 to findUnpackFormat_wrong3, unpackArchive_wrong1 to unpackArchive_wrong5." },
  { id := "sh-system", pyFile := "Lib/shutil.py", pyFns := ["disk_usage", "chown", "get_terminal_size", "_access_check", "_win_path_needs_curdir", "which", "__getattr__"]
    statement := "Each function does these steps in this order, with this outcome, and is the only one that does. disk_usage: The blocks that others can use, all blocks, and all but the free ones, each times the size of a block. chown: ValueError without a user and a group. None is -1. A user that is a str, and a group that is no int, is looked up; LookupError with its repr if there is none. Then os.chown gets the path, both numbers, dir_fd and follow_symlinks. get_terminal_size: COLUMNS and LINES if both are over 0. Else the size of the terminal of `sys.__stdout__` is asked for, or the fallback if that fails, for each that is not; a zero of it is the field of the fallback. Its parts, in their order: The int of a variable of the environment; 0 if it is missing or no int. _access_check: The path exists, then the access, then that it is no directory: the first of the first two that is false, else a bool. _win_path_needs_curdir: True without X_OK in the mode, else what Windows says for the decoded command. which: The directories and the names as in the parts; the first that is found, or None. Its parts, in their order: Only the directory of a command that has one. Else the path that is given, or PATH, or CS_PATH, or `os.defpath`; None for an empty one; it is cut at `os.pathsep`, as bytes for a command of bytes. On Windows the current directory is put before it if that is wanted. The extensions of a PATHEXT that are not empty, without the points at their ends, as bytes for a command of bytes. The command with each extension; before them the command itself if the mode has no X_OK or the command ends with one of them, both in upper case. The command itself; on Windows with the extensions of PATHEXT, or of the default for an empty one. A directory whose normal case is among those seen is passed over. Else each name is joined to it, in order, and the first path that passes `_access_check` is the end. __getattr__: `ExecError` warns, to be removed in 3.16, and is RuntimeError; any other name is an AttributeError with its repr."
    source := "Lib/shutil.py:1439-1449, 1467-1505, 1507-1550, 1556-1558, 1561-1568, 1571-1651, 1653-1663", status := .proven
    prop := ``Sh.System, thm := some ``Sh.system_proven
    notes := shScope ++ "disk_usage is the one for systems with os.statvfs. Wrong functions: diskUsage_wrong1 to diskUsage_wrong3, chown_wrong1 to chown_wrong5, getTerminalSize_wrong1 to getTerminalSize_wrong5, accessCheck_wrong1 to accessCheck_wrong3, winPathNeedsCurdir_wrong1 to winPathNeedsCurdir_wrong3, which_wrong1 to which_wrong6, moduleGetattr_wrong1 to moduleGetattr_wrong4." },
  { id := "sh-law-copy", pyFile := "Lib/shutil.py", pyFns := ["copyfileobj", "_fastcopy_sendfile"]
    statement := "For a source that gives its data in pieces, cut in any way and none of them empty before the end, copyfileobj with any length ends without an exception and the target has, after what it had, all bytes of the source in their order. For a kernel that sends from the offset it is given any number of bytes, but not 0 before the end of the file, _fastcopy_sendfile sends the whole file, each byte once."
    source := "Lib/shutil.py:249-257, 178-227", status := .proven
    prop := ``Sh.LawCopy, thm := some ``Sh.lawCopy_proven
    notes := shScope ++ "The reads, the writes and the kernel are assumed to work; then no other assumption on the outside is made. A stream that is not blocking and gives None is outside of the law. Loops have fuel for more passes than there are pieces, or bytes." },
  { id := "sh-law-tree", pyFile := "Lib/shutil.py", pyFns := ["copytree", "_copytree"]
    statement := "In a file system where each step does what it is for: copytree with symlinks=True and without ignore, for a source directory of any shape and a target where there is nothing, gives the target back; then the target has every file, link and directory of the source at the same path under it, with the same contents, and nothing else, and every other path is as it was."
    source := "Lib/shutil.py:611-657, 545-609", status := .proven
    prop := ``Sh.LawTree, thm := some ``Sh.lawTree_proven
    notes := shScope ++ "A tree has files and links with contents, and directories with different names; modes and times are not in it. The world of a nested copytree is the world with one level less, and the law holds for every depth. world_copies gives a world where all assumptions hold. Which errors are collected is in sh-copytree: one for each entry that fails, in their order, and those of a nested copy in its place." },
  { id := "sh-law-rmtree", pyFile := "Lib/shutil.py", pyFns := ["_rmtree_safe_fd", "_rmtree_safe_fd_step"]
    statement := "However _rmtree_safe_fd ends, with None or an exception, everything outside of the tree is as it was: an unlink or a rmdir is done only for a name in a directory of the tree, by the descriptor of that directory, or for the tree itself."
    source := "Lib/shutil.py:714-731, 733-803", status := .proven
    prop := ``Sh.LawRemove, thm := some ``Sh.lawRemove_proven
    notes := shScope ++ "Assumed of the outside: no other step changes what is outside of the tree, onexc included; an unlink or a rmdir of a name in a directory of the tree does not either; and a directory that was opened from one of the tree, or as the tree itself, is one of the tree if samestat says that it is the file that stat has seen. That the tree itself is gone at the end is not stated." },
  { id := "sh-law-move", pyFile := "Lib/shutil.py", pyFns := ["move"]
    statement := "In whatever way move ends, the source is as it was or all of it is at the target; and it is at the target if move gives a value. So after a copy that failed the source is not removed."
    source := "Lib/shutil.py:883-951", status := .proven
    prop := ``Sh.LawMove, thm := some ``Sh.lawMove_proven
    notes := shScope ++ "Assumed of the outside: only rename, unlink and rmtree can harm the source; rename and the copies (symlink, copytree, the copy function) have done all if they give a value, and have not harmed the source if they raise; nothing takes back what is at the target. When the copy is done instead of rename is in sh-move: exactly if rename raises OSError." },
  { id := "sh-law-which", pyFile := "Lib/shutil.py", pyFns := ["which"]
    statement := "For an outside that does not change: which gives the first path that passes _access_check, in the order of the directories and in each of them in the order of the names, or None if there is none. That a directory is not searched twice does not change that."
    source := "Lib/shutil.py:1571-1651", status := .proven
    prop := ``Sh.LawWhich, thm := some ``Sh.lawWhich_proven
    notes := shScope ++ "Assumed: directories with the same normal case have the same files. The directories and names that which takes from its arguments and the environment are in sh-system." },
  { id := "sh-law-formats", pyFile := "Lib/shutil.py", pyFns := ["get_archive_formats", "get_unpack_formats"]
    statement := "The list that both functions put in order has each format once, and the names go up."
    source := "Lib/shutil.py:1161-1169, 1262-1271", status := .proven
    prop := ``Sh.LawFormats, thm := some ``Sh.lawFormats_proven
    notes := shScope ++ "The order is that of the texts of the names, by code points." }]
end PyLean.TextLibs
