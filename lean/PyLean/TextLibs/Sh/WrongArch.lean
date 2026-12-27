import PyLean.TextLibs.Sh.Mutant
import PyLean.TextLibs.Sh.ArchSpec

/-! Wrong functions: none of them fulfils the statement of ArchSpec.lean. -/

namespace PyLean.TextLibs.Sh
/-- `_get_uid`: no `except ImportError` -/
theorem getUid_wrong1 : Refuted (getUid_only tW) (fun a => getUid (lose "ImportError" tW) a) :=
  bad getUid_only tW, (.at 3 [2]), { tape := [{ raise := some (errV "ImportError" 1) }] }
/-- `_get_uid`: no `except KeyError` -/
theorem getUid_wrong2 : Refuted (getUid_only tW) (fun a => getUid (lose "KeyError" tW) a) :=
  bad getUid_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [5]) }, { raise := some (errV "KeyError" 2) }] }
/-- `_get_uid`: 3 in place of 2 -/
theorem getUid_wrong3 : Refuted (getUid_only tW) (fun a => getUid (int' 2 3 tW) a) :=
  bad getUid_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }] }
/-- `_get_uid`: None is an object as any other -/
theorem getUid_wrong4 : Refuted (getUid_only tW) (fun a => getUid (noNone tW) a) :=
  bad getUid_only tW, (.at 0 []), { tape := [] }
/-- `_get_gid`: no `except ImportError` -/
theorem getGid_wrong1 : Refuted (getGid_only tW) (fun a => getGid (lose "ImportError" tW) a) :=
  bad getGid_only tW, (.at 3 [1]), { tape := [{ raise := some (errV "ModuleNotFoundError" 2) }] }
/-- `_get_gid`: no `except KeyError` -/
theorem getGid_wrong2 : Refuted (getGid_only tW) (fun a => getGid (lose "KeyError" tW) a) :=
  bad getGid_only tW, (.at 3 [0]), { tape := [{ o := (.at 3 [3]) }, { raise := some (errV "KeyError" 0) }] }
/-- `_get_gid`: 3 in place of 2 -/
theorem getGid_wrong3 : Refuted (getGid_only tW) (fun a => getGid (int' 2 3 tW) a) :=
  bad getGid_only tW, (.at 3 [2]), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }] }
/-- `_get_gid`: None is an object as any other -/
theorem getGid_wrong4 : Refuted (getGid_only tW) (fun a => getGid (noNone tW) a) :=
  bad getGid_only tW, (.at 0 []), { tape := [] }
/-- `_make_tarball`: leaves the archive open -/
theorem makeTarball_wrong1 : Refuted (tarball_only tW) (fun a => makeTarball (skip "_.close()" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) :=
  bad tarball_only tW, ((.at 3 [1]), (.at 3 [3]), (.at 0 []), (.int 0), (.at 0 []), (.at 0 []), (.at 3 [5]), (.at 0 [])), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, {}, { o := (.at 3 [0]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { o := (.at 3 [0]) }] }
/-- `_make_tarball`: `xz` in place of the text `bzip2` -/
theorem makeTarball_wrong2 : Refuted (tarball_only tW) (fun a => makeTarball (text' "bzip2" "xz" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) :=
  bad tarball_only tW, ((.at 3 [5]), (.at 3 [3]), (.at 2 [120, 122]), (.int 1), (.at 3 [5]), (.at 0 []), (.at 0 []), (.at 3 [1])), { tape := [{ b := true }, { b := true }, {}, { b := true }] }
/-- `_make_tarball`: without `os.path.abspath(_)` -/
theorem makeTarball_wrong3 : Refuted (tarball_only tW) (fun a => makeTarball (skip "os.path.abspath(_)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) :=
  bad tarball_only tW, ((.at 3 [1]), (.at 3 [3]), (.at 0 []), (.int 1), (.at 3 [4]), (.at 3 [3]), (.at 0 []), (.at 3 [3])), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }, { b := true }, { o := (.at 1 [0]) }, { o := (.at 3 [5]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }] }
/-- `_make_tarball`: the opposite of every truth -/
theorem makeTarball_wrong4 : Refuted (tarball_only tW) (fun a => makeTarball (denyAll tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) :=
  bad tarball_only tW, ((.at 3 [1]), (.at 3 [2]), (.at 0 []), (.int 0), (.at 0 []), (.at 0 []), (.at 3 [2]), (.at 3 [4])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [2]) }, { raise := some (errV "OSError" 0) }] }
/-- `_make_tarball`: `_get_gid(_)` in place of `_get_uid(_)` -/
theorem makeTarball_wrong5 : Refuted (tarball_only tW) (fun a => makeTarball (swap "_get_uid(_)" "_get_gid(_)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) :=
  bad tarball_only tW, ((.at 3 [2]), (.at 3 [5]), (.at 0 []), (.int 1), (.at 0 []), (.at 3 [5]), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { b := true }, { o := (.at 1 [1]) }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }] }
/-- `_set_uid_gid`: without `gname` -/
theorem setUidGid_wrong1 : Refuted (owner_only tW) (fun a => setOwner (skip "gname" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad owner_only tW, ((.at 3 [0]), (.at 3 [1]), (.at 3 [1]), (.at 0 []), (.at 3 [1])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [5]) }] }
/-- `_set_uid_gid`: `gid` in place of `uid` -/
theorem setUidGid_wrong2 : Refuted (owner_only tW) (fun a => setOwner (swap "uid" "gid" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad owner_only tW, ((.at 0 []), (.at 3 [3]), (.at 3 [1]), (.at 3 [4]), (.at 3 [5])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [0]) }] }
/-- `_set_uid_gid`: None is an object as any other -/
theorem setUidGid_wrong3 : Refuted (owner_only tW) (fun a => setOwner (noNone tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad owner_only tW, ((.at 0 []), (.at 3 [2]), (.at 3 [4]), (.at 0 []), (.at 3 [4])), { tape := [] }
/-- `_make_zipfile`: leaves the archive open -/
theorem makeZipfile_wrong1 : Refuted (zipfile_only tW 10) (fun a => makeZipfile (skip "_.__exit__()" tW) 10 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad zipfile_only tW 10, ((.at 3 [3]), (.at 3 [2]), (.int 0), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, {}, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, { raise := some (errV "OSError" 2) }, { o := (.at 3 [5]) }] }
/-- `_make_zipfile`: leaves out all files -/
theorem makeZipfile_wrong2 : Refuted (zipfile_only tW 10) (fun a => makeZipfile (skip "os.path.isfile(_)" tW) 10 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad zipfile_only tW 10, ((.at 3 [3]), (.at 3 [5]), (.int 0), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }, {}, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }, {}, { o := (.at 3 [3]) }, { o := (tupV [(.at 3 [2]), (.at 3 [2]), (lstV [(.at 3 [3])])]), stop := false }, { o := (.at 3 [5]) }, { o := (lstV []) }, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 1 [0]) }, {}, { o := (.at 3 [0]) }] }
/-- `_make_zipfile`: the opposite of `_ != _` -/
theorem makeZipfile_wrong3 : Refuted (zipfile_only tW 10) (fun a => makeZipfile (deny "_ != _" tW) 10 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad zipfile_only tW 10, ((.at 3 [5]), (.at 3 [2]), (.int 0), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }, {}, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [0]) }, {}, { o := (.at 3 [2]) }, {}, { o := (.at 3 [3]) }] }
/-- `_make_zipfile`: takes the path of the walk as the name -/
theorem makeZipfile_wrong4 : Refuted (zipfile_only tW 10) (fun a => makeZipfile (skip1 "os.path.relpath(_, _)" tW) 10 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad zipfile_only tW 10, ((.at 3 [3]), (.at 3 [2]), (.int 0), (.at 3 [4]), (.at 3 [5])), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { b := true }, { o := (.at 1 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, {}, { o := (.at 3 [4]) }, { o := (tupV [(.at 3 [2]), (.at 3 [1]), (lstV [])]), stop := false }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (lstV []) }, {}, { o := (.at 3 [2]) }, { o := (.at 3 [1]) }] }
/-- `_make_zipfile`: the opposite of every truth -/
theorem makeZipfile_wrong5 : Refuted (zipfile_only tW 10) (fun a => makeZipfile (denyAll tW) 10 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad zipfile_only tW 10, ((.at 3 [4]), (.at 3 [3]), (.int 1), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, {}] }
/-- `get_archive_formats`: 1 in place of 2 -/
theorem getArchiveFormats_wrong1 : Refuted (archiveFormats_only tW keyV) (fun (_ : Unit) => getArchiveFormats (int' 2 1 tW) keyV) :=
  bad archiveFormats_only tW keyV, (), { tape := [{ o := (lstV [(tupV [(.at 2 []), (.at 3 [3])])]) }, { o := (.at 3 [2]) }] }
/-- `get_archive_formats`: the other way round -/
theorem getArchiveFormats_wrong2 : Refuted (archiveFormats_only tW keyV) (fun (_ : Unit) => getArchiveFormats ({ tW with lst := fun l => lstV l.reverse }) keyV) :=
  bad archiveFormats_only tW keyV, (), { tape := [{ o := (lstV [(tupV [(.at 2 []), (.at 3 [4])]), (tupV [(.at 2 [98]), (.at 3 [2])])]) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }] }
/-- `get_archive_formats`: `_UNPACK_FORMATS.items()` in place of `_ARCHIVE_FORMATS.items()` -/
theorem getArchiveFormats_wrong3 : Refuted (archiveFormats_only tW keyV) (fun (_ : Unit) => getArchiveFormats (swap "_ARCHIVE_FORMATS.items()" "_UNPACK_FORMATS.items()" tW) keyV) :=
  bad archiveFormats_only tW keyV, (), { tape := [{ o := (lstV []) }] }
/-- `get_unpack_formats`: 2 in place of 3 -/
theorem getUnpackFormats_wrong1 : Refuted (unpackFormats_only tW keyV) (fun (_ : Unit) => getUnpackFormats (int' 3 2 tW) keyV) :=
  bad unpackFormats_only tW keyV, (), { tape := [{ o := (lstV [(tupV [(.at 2 []), (.at 3 [2])])]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }] }
/-- `get_unpack_formats`: the other way round -/
theorem getUnpackFormats_wrong2 : Refuted (unpackFormats_only tW keyV) (fun (_ : Unit) => getUnpackFormats ({ tW with lst := fun l => lstV l.reverse }) keyV) :=
  bad unpackFormats_only tW keyV, (), { tape := [{ o := (lstV [(tupV [(.at 2 []), (.at 3 [0])]), (tupV [(.at 2 [97]), (.at 3 [3])])]) }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }] }
/-- `get_unpack_formats`: `_ARCHIVE_FORMATS.items()` in place of `_UNPACK_FORMATS.items()` -/
theorem getUnpackFormats_wrong3 : Refuted (unpackFormats_only tW keyV) (fun (_ : Unit) => getUnpackFormats (swap "_UNPACK_FORMATS.items()" "_ARCHIVE_FORMATS.items()" tW) keyV) :=
  bad unpackFormats_only tW keyV, (), { tape := [{ o := (lstV []) }] }
/-- `register_archive_format`: the opposite of every truth -/
theorem registerArchiveFormat_wrong1 : Refuted (register_only tW) (fun a => registerArchive (denyAll tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad register_only tW, ((.at 3 [1]), (.at 3 [3]), (.at 0 []), none), { tape := [{ o := (.at 3 [3]) }, {}, {}] }
/-- `register_archive_format`: the opposite of `isinstance(_, (tuple, list))` -/
theorem registerArchiveFormat_wrong2 : Refuted (register_only tW) (fun a => registerArchive (deny "isinstance(_, (tuple, list))" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad register_only tW, ((.at 3 [4]), (.at 3 [3]), (.at 0 []), none), { tape := [{ o := (.at 3 [0]) }, { b := true }, {}] }
/-- `register_archive_format`: without `len(_)` -/
theorem registerArchiveFormat_wrong3 : Refuted (register_only tW) (fun a => registerArchive (skip "len(_)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad register_only tW, ((.at 3 [5]), (.at 3 [1]), (tupV [(.at 3 [5]), (tupV [(.int 1), (.int 2)])]), none), { tape := [{ o := (.at 3 [1]) }, { b := true }, { b := true }, { b := true }, {}] }
/-- `register_archive_format`: the arguments of `_ARCHIVE_FORMATS[_] = _` the other way round -/
theorem registerArchiveFormat_wrong4 : Refuted (register_only tW) (fun a => registerArchive (turn "_ARCHIVE_FORMATS[_] = _" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad register_only tW, ((.at 3 [4]), (.at 3 [0]), (.at 0 []), (some (.at 3 [2]))), { tape := [{ o := (.at 3 [5]) }, { b := true }, { b := true }, { o := (.at 3 [4]) }] }
/-- `register_archive_format`: without `_ARCHIVE_FORMATS[_] = _` -/
theorem registerArchiveFormat_wrong5 : Refuted (register_only tW) (fun a => registerArchive (skip "_ARCHIVE_FORMATS[_] = _" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad register_only tW, ((.at 3 [4]), (.at 3 [0]), (.at 0 []), (some (.at 3 [2]))), { tape := [{ o := (.at 3 [5]) }, { b := true }, { b := true }, { o := (.at 3 [4]) }] }
/-- `unregister_archive_format`: without `del _ARCHIVE_FORMATS[_]` -/
theorem unregisterArchiveFormat_wrong1 : Refuted (unregister_only tW) (fun a => unregisterArchive (skip "del _ARCHIVE_FORMATS[_]" tW) a) :=
  bad unregister_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [2]) }] }
/-- `unregister_archive_format`: `del _UNPACK_FORMATS[_]` in place of `del _ARCHIVE_FORMATS[_]` -/
theorem unregisterArchiveFormat_wrong2 : Refuted (unregister_only tW) (fun a => unregisterArchive (swap "del _ARCHIVE_FORMATS[_]" "del _UNPACK_FORMATS[_]" tW) a) :=
  bad unregister_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [2]) }] }
/-- `unregister_archive_format`: another argument -/
theorem unregisterArchiveFormat_wrong3 : Refuted (unregister_only tW) (fun a => unregisterArchive ({ tW with call := fun n a => tW.call n (a ++ a) }) a) :=
  bad unregister_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [2]) }] }
/-- `make_archive`: no `except KeyError` -/
theorem makeArchive_wrong1 : Refuted (archive_only tW) (fun a => makeArchive (lose "KeyError" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) :=
  bad archive_only tW, ((.at 3 [5]), (.at 3 [4]), (.at 0 []), (.at 0 []), (.int 1), (.at 0 []), (.at 0 []), (.at 3 [5])), { tape := [{ o := (.at 3 [0]) }, { raise := some (errV "KeyError" 2) }, { t := [97] }] }
/-- `make_archive`: does not change the directory -/
theorem makeArchive_wrong2 : Refuted (archive_only tW) (fun a => makeArchive (skip "os.chdir(_)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) :=
  bad archive_only tW, ((.at 3 [0]), (.at 3 [2]), (.at 3 [3]), (.at 3 [0]), (.at 3 [4]), (.at 3 [2]), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [3]) }, { o := (.at 3 [3]) }, { o := (lstV []) }, { o := (.at 3 [1]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (.at 1 [1]) }, {}, { o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { b := true }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }] }
/-- `make_archive`: without `stat.S_ISDIR(_)` -/
theorem makeArchive_wrong3 : Refuted (archive_only tW) (fun a => makeArchive (skip "stat.S_ISDIR(_)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) :=
  bad archive_only tW, ((.at 3 [3]), (.at 3 [1]), (.at 3 [2]), (.at 0 []), (.int 0), (.at 0 []), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (lstV []) }, { o := (.at 3 [3]) }, { o := (.at 3 [1]) }, { o := (.at 3 [1]) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 1 [0]) }] }
/-- `make_archive`: the opposite of every truth -/
theorem makeArchive_wrong4 : Refuted (archive_only tW) (fun a => makeArchive (denyAll tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) :=
  bad archive_only tW, ((.at 3 [3]), (.at 3 [1]), (.at 3 [2]), (.at 0 []), (.int 0), (.at 0 []), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (lstV []) }, { o := (.at 3 [3]) }, { o := (.at 3 [1]) }, { o := (.at 3 [1]) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 1 [0]) }] }
/-- `make_archive`: `root` in place of the text `root_dir` -/
theorem makeArchive_wrong5 : Refuted (archive_only tW) (fun a => makeArchive (text' "root_dir" "root" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) :=
  bad archive_only tW, ((.at 3 [1]), (.at 3 [0]), (.at 3 [1]), (.at 0 []), (.int 1), (.at 3 [0]), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { o := (.at 3 [2]) }, { o := (lstV []) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, { o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }, { o := (.at 3 [1]) }, { o := (.at 1 [1]) }, { b := true }, { o := (.at 3 [1]) }] }
/-- `make_archive`: keeps the name relative -/
theorem makeArchive_wrong6 : Refuted (archive_only tW) (fun a => makeArchive (skip1 "os.path.abspath(_)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) :=
  bad archive_only tW, ((.at 3 [0]), (.at 3 [2]), (.at 3 [3]), (.at 3 [0]), (.at 3 [4]), (.at 3 [2]), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [3]) }, { o := (.at 3 [3]) }, { o := (lstV []) }, { o := (.at 3 [1]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (.at 1 [1]) }, {}, { o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { b := true }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }] }
/-- `_check_unpack_options`: the opposite of every truth -/
theorem checkUnpackOptions_wrong1 : Refuted (check_only tW) (fun a => checkUnpack (denyAll tW) a.1 a.2) :=
  bad check_only tW, ((lstV []), (.at 3 [1])), { tape := [{ o := (lstV []) }, { o := (.at 3 [0]) }, { b := true }] }
/-- `_check_unpack_options`: sees no extension that is registered -/
theorem checkUnpackOptions_wrong2 : Refuted (check_only tW) (fun a => checkUnpack ({ tW with same := fun _ _ => false }) a.1 a.2) :=
  bad check_only tW, ((lstV [(.at 2 [46, 97]), (.at 2 [46, 101]), (.at 2 [46, 98])]), (.at 3 [3])), { tape := [{ o := (lstV [(tupV [(.at 2 []), (.at 3 [3])])]) }, { o := (lstV [(.at 2 [46, 97]), (.at 2 [46, 100])]) }] }
/-- `_check_unpack_options`: `ValueError` in place of `RegistryError` -/
theorem checkUnpackOptions_wrong3 : Refuted (check_only tW) (fun a => checkUnpack (swap "RegistryError" "ValueError" tW) a.1 a.2) :=
  bad check_only tW, ((lstV [(.at 2 [46, 97]), (.at 2 [46, 101]), (.at 2 [46, 98])]), (.at 3 [3])), { tape := [{ o := (lstV [(tupV [(.at 2 []), (.at 3 [3])])]) }, { o := (lstV [(.at 2 [46, 97]), (.at 2 [46, 100])]) }] }
/-- `_check_unpack_options`: without `callable(_)` -/
theorem checkUnpackOptions_wrong4 : Refuted (check_only tW) (fun a => checkUnpack (skip "callable(_)" tW) a.1 a.2) :=
  bad check_only tW, ((lstV []), (.at 3 [1])), { tape := [{ o := (lstV []) }, { o := (.at 3 [0]) }, { b := true }] }
/-- `register_unpack_format`: without `_check_unpack_options(_, _, _)` -/
theorem registerUnpackFormat_wrong1 : Refuted (registerUnpack_only tW) (fun a => registerUnpack (skip "_check_unpack_options(_, _, _)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad registerUnpack_only tW, ((.at 3 [1]), (.at 3 [4]), (.at 3 [5]), (.at 0 []), none), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [2]) }] }
/-- `register_unpack_format`: without `_UNPACK_FORMATS[_] = _` -/
theorem registerUnpackFormat_wrong2 : Refuted (registerUnpack_only tW) (fun a => registerUnpack (skip "_UNPACK_FORMATS[_] = _" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad registerUnpack_only tW, ((.at 3 [1]), (.at 3 [4]), (.at 3 [5]), (.at 0 []), none), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [2]) }] }
/-- `register_unpack_format`: a list as the entry -/
theorem registerUnpackFormat_wrong3 : Refuted (registerUnpack_only tW) (fun a => registerUnpack ({ tW with tup := lstV }) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad registerUnpack_only tW, ((.at 3 [1]), (.at 3 [4]), (.at 3 [5]), (.at 0 []), none), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [2]) }] }
/-- `unregister_unpack_format`: without `del _UNPACK_FORMATS[_]` -/
theorem unregisterUnpackFormat_wrong1 : Refuted (unregisterUnpack_only tW) (fun a => unregisterUnpack (skip "del _UNPACK_FORMATS[_]" tW) a) :=
  bad unregisterUnpack_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [0]) }] }
/-- `unregister_unpack_format`: `del _ARCHIVE_FORMATS[_]` in place of `del _UNPACK_FORMATS[_]` -/
theorem unregisterUnpackFormat_wrong2 : Refuted (unregisterUnpack_only tW) (fun a => unregisterUnpack (swap "del _UNPACK_FORMATS[_]" "del _ARCHIVE_FORMATS[_]" tW) a) :=
  bad unregisterUnpack_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [0]) }] }
/-- `unregister_unpack_format`: another argument -/
theorem unregisterUnpackFormat_wrong3 : Refuted (unregisterUnpack_only tW) (fun a => unregisterUnpack ({ tW with call := fun n a => tW.call n (a ++ a) }) a) :=
  bad unregisterUnpack_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [0]) }] }
/-- `_ensure_directory`: the opposite of every truth -/
theorem ensureDirectory_wrong1 : Refuted (ensure_only tW) (fun a => ensureDirectory (denyAll tW) a) :=
  bad ensure_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }, { b := true }] }
/-- `_ensure_directory`: the path itself -/
theorem ensureDirectory_wrong2 : Refuted (ensure_only tW) (fun a => ensureDirectory (skip1 "os.path.dirname(_)" tW) a) :=
  bad ensure_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }, { b := true }] }
/-- `_ensure_directory`: without `os.makedirs(_)` -/
theorem ensureDirectory_wrong3 : Refuted (ensure_only tW) (fun a => ensureDirectory (skip "os.makedirs(_)" tW) a) :=
  bad ensure_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [3]) }, {}, { o := (.at 3 [4]) }] }
/-- `_unpack_zipfile`: without `_ignore_invalid_names` -/
theorem unpackZipfile_wrong1 : Refuted (unzip_only tW) (fun a => unpackZip (skip "_ignore_invalid_names" tW) a.1 a.2) :=
  bad unzip_only tW, ((.at 3 [2]), (.at 3 [5])), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }, { b := true }, { o := (.at 3 [1]) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }] }
/-- `_unpack_zipfile`: leaves the archive open -/
theorem unpackZipfile_wrong2 : Refuted (unzip_only tW) (fun a => unpackZip (skip "_.__exit__()" tW) a.1 a.2) :=
  bad unzip_only tW, ((.at 3 [2]), (.at 3 [5])), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }, { b := true }, { o := (.at 3 [1]) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }] }
/-- `_unpack_zipfile`: the opposite of every truth -/
theorem unpackZipfile_wrong3 : Refuted (unzip_only tW) (fun a => unpackZip (denyAll tW) a.1 a.2) :=
  bad unzip_only tW, ((.at 3 [5]), (.at 3 [3])), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [5]) }, {}, {}] }
/-- `_unpack_zipfile`: `ValueError` in place of `ReadError` -/
theorem unpackZipfile_wrong4 : Refuted (unzip_only tW) (fun a => unpackZip (swap "ReadError" "ValueError" tW) a.1 a.2) :=
  bad unzip_only tW, ((.at 3 [5]), (.at 3 [3])), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [5]) }, {}, {}] }
/-- `_unpack_tarfile`: no `except tarfile.TarError` -/
theorem unpackTarfile_wrong1 : Refuted (untar_only tW) (fun a => unpackTar (lose "tarfile.TarError" tW) a.1 a.2.1 a.2.2) :=
  bad untar_only tW, ((.at 3 [0]), (.at 3 [3]), (.at 0 [])), { tape := [{ o := (.at 3 [0]) }, { raise := some (errV "tarfile.TarError" 0) }, {}] }
/-- `_unpack_tarfile`: leaves the archive open -/
theorem unpackTarfile_wrong2 : Refuted (untar_only tW) (fun a => unpackTar (skip "_.close()" tW) a.1 a.2.1 a.2.2) :=
  bad untar_only tW, ((.at 3 [1]), (.at 3 [4]), (.at 0 [])), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 3 [3]) }] }
/-- `_unpack_tarfile`: the arguments of `_.extractall(_, filter=_)` the other way round -/
theorem unpackTarfile_wrong3 : Refuted (untar_only tW) (fun a => unpackTar (turn "_.extractall(_, filter=_)" tW) a.1 a.2.1 a.2.2) :=
  bad untar_only tW, ((.at 3 [1]), (.at 3 [4]), (.at 0 [])), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 3 [3]) }] }
/-- `_unpack_tarfile`: `except tarfile.TarError` takes every exception -/
theorem unpackTarfile_wrong4 : Refuted (untar_only tW) (fun a => unpackTar (grab "tarfile.TarError" tW) a.1 a.2.1 a.2.2) :=
  bad untar_only tW, ((.at 3 [1]), (.at 3 [3]), (.at 0 [])), { tape := [{ o := (.at 3 [3]) }, { raise := some (errV "OSError" 2) }] }
/-- `_find_unpack_format`: the opposite of every truth -/
theorem findUnpackFormat_wrong1 : Refuted (find_only tW) (fun a => findFormat (denyAll tW) a) :=
  bad find_only tW, (.at 3 [1]), { tape := [{ o := (lstV [(tupV [(.at 2 []), (.at 3 [4])])]) }, { o := (lstV [(.at 2 [46, 98])]) }, { o := (.at 1 [0]) }] }
/-- `_find_unpack_format`: the arguments of `_.endswith(_)` the other way round -/
theorem findUnpackFormat_wrong2 : Refuted (find_only tW) (fun a => findFormat (turn "_.endswith(_)" tW) a) :=
  bad find_only tW, (.at 3 [1]), { tape := [{ o := (lstV [(tupV [(.at 2 []), (.at 3 [4])])]) }, { o := (lstV [(.at 2 [46, 98])]) }, { o := (.at 1 [0]) }] }
/-- `_find_unpack_format`: 1 in place of 0 -/
theorem findUnpackFormat_wrong3 : Refuted (find_only tW) (fun a => findFormat (int' 0 1 tW) a) :=
  bad find_only tW, (.at 3 [1]), { tape := [{ o := (lstV [(tupV [(.at 2 []), (.at 3 [2])])]) }, { o := (lstV []) }] }
/-- `unpack_archive`: no `except KeyError` -/
theorem unpackArchive_wrong1 : Refuted (unpack_only tW) (fun a => unpackArchive (lose "KeyError" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad unpack_only tW, ((.at 3 [5]), (.at 0 []), (.at 3 [2]), (.at 3 [3])), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [0]) }, { o := (.at 3 [3]) }, { o := (.at 3 [3]) }, { raise := some (errV "KeyError" 1) }, { t := [98, 47, 99] }] }
/-- `unpack_archive`: None is an object as any other -/
theorem unpackArchive_wrong2 : Refuted (unpack_only tW) (fun a => unpackArchive (noNone tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad unpack_only tW, ((.at 3 [3]), (.at 0 []), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 3 [3]) }, { raise := some (errV "OSError" 0) }] }
/-- `unpack_archive`: `filters` in place of the text `filter` -/
theorem unpackArchive_wrong3 : Refuted (unpack_only tW) (fun a => unpackArchive (text' "filter" "filters" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad unpack_only tW, ((.at 3 [1]), (.at 3 [0]), (.at 3 [4]), (.at 3 [4])), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [4]) }, { o := (.at 3 [4]) }, { o := (lstV []) }, { o := (.at 3 [0]) }] }
/-- `unpack_archive`: without `_find_unpack_format(_)` -/
theorem unpackArchive_wrong4 : Refuted (unpack_only tW) (fun a => unpackArchive (skip "_find_unpack_format(_)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad unpack_only tW, ((.at 3 [0]), (.at 3 [4]), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, { o := (.at 0 []) }, {}] }
/-- `unpack_archive`: 2 in place of 1 -/
theorem unpackArchive_wrong5 : Refuted (unpack_only tW) (fun a => unpackArchive (int' 1 2 tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad unpack_only tW, ((.at 3 [2]), (.at 3 [1]), (.at 3 [3]), (.at 0 [])), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [1]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (lstV []) }, { o := (.at 3 [0]) }] }
/-- `disk_usage`: `_.f_bfree` in place of `_.f_bavail` -/
theorem diskUsage_wrong1 : Refuted (usage_only tW) (fun a => diskUsage (swap "_.f_bavail" "_.f_bfree" tW) a) :=
  bad usage_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [2]) }, { raise := some (errV "OSError" 2) }] }
/-- `disk_usage`: without `_.f_bfree` -/
theorem diskUsage_wrong2 : Refuted (usage_only tW) (fun a => diskUsage (skip "_.f_bfree" tW) a) :=
  bad usage_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [4]) }, {}, {}, { i := 4096 }, {}, { i := 1 }, {}, { i := 4096 }, { o := (.at 3 [4]) }] }
/-- `disk_usage`: the arguments of `_ntuple_diskusage(_, _, _)` the other way round -/
theorem diskUsage_wrong3 : Refuted (usage_only tW) (fun a => diskUsage (turn "_ntuple_diskusage(_, _, _)" tW) a) :=
  bad usage_only tW, (.at 3 [0]), { tape := [{ o := (.at 3 [3]) }, {}, { i := 4096 }, { i := 1000000 }, { i := 4096 }, {}, {}, {}, { o := (.at 3 [4]) }] }
/-- `chown`: None is an object as any other -/
theorem chown_wrong1 : Refuted (chown_only tW) (fun a => chown (noNone tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad chown_only tW, ((.at 3 [5]), (.at 0 []), (.at 0 []), (.at 0 []), (.at 3 [2])), { tape := [{ o := (.at 3 [0]) }] }
/-- `chown`: the opposite of `isinstance(_, str)` -/
theorem chown_wrong2 : Refuted (chown_only tW) (fun a => chown (deny "isinstance(_, str)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad chown_only tW, ((.at 3 [2]), (.at 3 [0]), (.at 0 []), (.at 0 []), (.at 1 [1])), { tape := [{ o := (.at 3 [2]) }, {}, { o := (.at 3 [1]) }] }
/-- `chown`: the opposite of `isinstance(_, int)` -/
theorem chown_wrong3 : Refuted (chown_only tW) (fun a => chown (deny "isinstance(_, int)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad chown_only tW, ((.at 3 [4]), (.at 0 []), (.at 3 [4]), (.at 0 []), (.at 1 [0])), { tape := [{ o := (.at 3 [5]) }, { b := true }, { o := (.at 3 [2]) }] }
/-- `chown`: 0 in place of -1 -/
theorem chown_wrong4 : Refuted (chown_only tW) (fun a => chown (int' (-1) 0 tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad chown_only tW, ((.at 3 [4]), (.at 0 []), (.at 3 [4]), (.at 0 []), (.at 1 [0])), { tape := [{ o := (.at 3 [5]) }, { b := true }, { o := (.at 3 [2]) }] }
/-- `chown`: `_get_uid(_)` in place of `_get_gid(_)` -/
theorem chown_wrong5 : Refuted (chown_only tW) (fun a => chown (swap "_get_gid(_)" "_get_uid(_)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad chown_only tW, ((.at 3 [3]), (.at 0 []), (.at 3 [2]), (.at 3 [2]), (.at 1 [1])), { tape := [{ o := (.at 3 [1]) }, {}, { o := (.at 0 []) }, {}] }
/-- `get_terminal_size`: no `except KeyError` -/
theorem getTerminalSize_wrong1 : Refuted (terminal_only tW) (fun a => getTerminalSize (lose "KeyError" tW) a) :=
  bad terminal_only tW, (some (.at 3 [5])), { tape := [{ o := (.at 3 [1]) }, { raise := some (errV "KeyError" 0) }, { raise := some (errV "AttributeError" 2) }] }
/-- `get_terminal_size`: no `except AttributeError` -/
theorem getTerminalSize_wrong2 : Refuted (terminal_only tW) (fun a => getTerminalSize (lose "AttributeError" tW) a) :=
  bad terminal_only tW, none, { tape := [{ o := (.at 3 [0]) }, { i := -1 }, { o := (.at 3 [0]) }, { i := -1 }, { o := (.at 3 [2]) }, { raise := some (errV "AttributeError" 0) }, { o := (.at 3 [1]) }, { o := (.int 0) }, { o := (.int 0) }, { raise := some (errV "OSError" 0) }] }
/-- `get_terminal_size`: 100 in place of 80 -/
theorem getTerminalSize_wrong3 : Refuted (terminal_only tW) (fun a => getTerminalSize (int' 80 100 tW) a) :=
  bad terminal_only tW, none, { tape := [{ o := (.at 3 [3]) }, { i := 1 }, { o := (.at 3 [4]) }, { i := 80 }, { o := (.at 3 [4]) }] }
/-- `get_terminal_size`: the opposite of every truth -/
theorem getTerminalSize_wrong4 : Refuted (terminal_only tW) (fun a => getTerminalSize (denyAll tW) a) :=
  bad terminal_only tW, none, { tape := [{ o := (.at 3 [0]) }, { i := 1 }, { o := (.at 3 [5]) }, {}, { o := (.at 3 [5]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { o := (.int 7) }, { o := (.at 3 [3]) }] }
/-- `get_terminal_size`: `LINES` in place of the text `COLUMNS` -/
theorem getTerminalSize_wrong5 : Refuted (terminal_only tW) (fun a => getTerminalSize (text' "COLUMNS" "LINES" tW) a) :=
  bad terminal_only tW, (some (.at 3 [5])), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `_access_check`: the opposite of every truth -/
theorem accessCheck_wrong1 : Refuted (access_only tW) (fun a => accessCheck (denyAll tW) a.1 a.2) :=
  bad access_only tW, ((.at 3 [2]), (.at 3 [5])), { tape := [{ o := (.at 3 [2]) }, {}] }
/-- `_access_check`: takes a directory too -/
theorem accessCheck_wrong2 : Refuted (access_only tW) (fun a => accessCheck (skip "os.path.isdir(_)" tW) a.1 a.2) :=
  bad access_only tW, ((.at 3 [5]), (.at 3 [4])), { tape := [{ o := (.at 3 [0]) }, { b := true }, { o := (.at 3 [3]) }, { b := true }, { o := (.at 3 [0]) }, { b := true }] }
/-- `_access_check`: the arguments of `os.access(_, _)` the other way round -/
theorem accessCheck_wrong3 : Refuted (access_only tW) (fun a => accessCheck (turn "os.access(_, _)" tW) a.1 a.2) :=
  bad access_only tW, ((.at 3 [1]), (.at 3 [4])), { tape := [{ o := (.at 3 [1]) }, { b := true }, { o := (.at 3 [3]) }, {}] }
/-- `_win_path_needs_curdir`: the opposite of every truth -/
theorem winPathNeedsCurdir_wrong1 : Refuted (curdir_only tW) (fun a => needsCurdir (denyAll tW) a.1 a.2) :=
  bad curdir_only tW, ((.at 3 [5]), (.at 3 [1])), { tape := [{ o := (.at 3 [2]) }, {}] }
/-- `_win_path_needs_curdir`: the command as it is -/
theorem winPathNeedsCurdir_wrong2 : Refuted (curdir_only tW) (fun a => needsCurdir (skip1 "os.fsdecode(_)" tW) a.1 a.2) :=
  bad curdir_only tW, ((.at 3 [1]), (.at 3 [4])), { tape := [{ o := (.at 3 [1]) }, { b := true }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }] }
/-- `_win_path_needs_curdir`: `os.R_OK` in place of `os.X_OK` -/
theorem winPathNeedsCurdir_wrong3 : Refuted (curdir_only tW) (fun a => needsCurdir (swap "os.X_OK" "os.R_OK" tW) a.1 a.2) :=
  bad curdir_only tW, ((.at 3 [5]), (.at 3 [1])), { tape := [{ o := (.at 3 [2]) }, {}] }
/-- `which`: no `except AttributeError` -/
theorem which_wrong1 : Refuted (which_only tW) (fun a => which (lose "AttributeError" tW) a.1 a.2.1 a.2.2) :=
  bad which_only tW, ((.at 3 [1]), (.at 3 [3]), (.at 0 [])), { tape := [{ b := true }, { o := (tupV [(.at 2 []), (.at 3 [0])]) }, { o := (.at 0 []) }, { raise := some (errV "AttributeError" 2) }, { o := (.at 3 [0]) }, {}] }
/-- `which`: without `_access_check(_, _)` -/
theorem which_wrong2 : Refuted (which_only tW) (fun a => which (skip "_access_check(_, _)" tW) a.1 a.2.1 a.2.2) :=
  bad which_only tW, ((.at 3 [5]), (.at 3 [0]), (.at 0 [])), { tape := [{}, { o := (tupV [(.at 3 [0]), (.at 3 [5])]) }, { b := true }, {}, { o := (.at 3 [1]) }, { o := (.at 3 [0]) }, { o := (.at 1 [0]) }] }
/-- `which`: searches a directory twice -/
theorem which_wrong3 : Refuted (which_only tW) (fun a => which ({ tW with same := fun _ _ => false }) a.1 a.2.1 a.2.2) :=
  bad which_only tW, ((.at 3 [0]), (.at 3 [5]), (.at 0 [])), { tape := [{}, { o := (tupV [(.at 2 []), (.at 3 [3])]) }, { o := (.at 3 [5]) }, { b := true }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (lstV [(.at 3 [5]), (.at 3 [5])]) }, {}, {}, { o := (.at 2 [120]) }, { o := (.at 3 [2]) }, { o := (.at 1 [0]) }, { o := (.at 2 [120]) }] }
/-- `which`: the opposite of `isinstance(_, bytes)` -/
theorem which_wrong4 : Refuted (which_only tW) (fun a => which (deny "isinstance(_, bytes)" tW) a.1 a.2.1 a.2.2) :=
  bad which_only tW, ((.at 3 [5]), (.at 3 [4]), (.at 0 [])), { tape := [{ b := true }, { o := (tupV [(.at 2 []), (.at 3 [4])]) }, { o := (.at 3 [1]) }, { b := true }, { raise := some (errV "OSError" 0) }] }
/-- `which`: without `_win_path_needs_curdir(_, _)` -/
theorem which_wrong5 : Refuted (which_only tW) (fun a => which (skip "_win_path_needs_curdir(_, _)" tW) a.1 a.2.1 a.2.2) :=
  bad which_only tW, ((.at 3 [2]), (.at 3 [0]), (.at 3 [3])), { tape := [{}, { o := (tupV [(.at 2 []), (.at 3 [3])]) }, { b := true }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (lstV []) }, { b := true }, { o := (.at 3 [2]) }, {}, {}] }
/-- `which`: without `sys.platform == 'win32'` -/
theorem which_wrong6 : Refuted (which_only tW) (fun a => which (skip "sys.platform == 'win32'" tW) a.1 a.2.1 a.2.2) :=
  bad which_only tW, ((.at 3 [5]), (.at 3 [0]), (.at 0 [])), { tape := [{}, { o := (tupV [(.at 3 [0]), (.at 3 [5])]) }, { b := true }, {}, { o := (.at 3 [1]) }, { o := (.at 3 [0]) }, { o := (.at 1 [0]) }] }
/-- `__getattr__`: the opposite of `_ == _` -/
theorem moduleGetattr_wrong1 : Refuted (getattr_only tW) (fun a => moduleGetattr (deny "_ == _" tW) a) :=
  bad getattr_only tW, (.at 3 [1]), { tape := [{}, {}] }
/-- `__getattr__`: `OSError` in place of `RuntimeError` -/
theorem moduleGetattr_wrong2 : Refuted (getattr_only tW) (fun a => moduleGetattr (swap "RuntimeError" "OSError" tW) a) :=
  bad getattr_only tW, (.at 3 [1]), { tape := [{ b := true }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, {}, { o := (.at 3 [4]) }] }
/-- `__getattr__`: without `warnings._deprecated(_, _, remove=_)` -/
theorem moduleGetattr_wrong3 : Refuted (getattr_only tW) (fun a => moduleGetattr (skip "warnings._deprecated(_, _, remove=_)" tW) a) :=
  bad getattr_only tW, (.at 3 [1]), { tape := [{ b := true }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, {}, { o := (.at 3 [4]) }] }
/-- `__getattr__`: `NameError` in place of `AttributeError` -/
theorem moduleGetattr_wrong4 : Refuted (getattr_only tW) (fun a => moduleGetattr (swap "AttributeError" "NameError" tW) a) :=
  bad getattr_only tW, (.at 3 [1]), { tape := [{}, {}] }
end PyLean.TextLibs.Sh
