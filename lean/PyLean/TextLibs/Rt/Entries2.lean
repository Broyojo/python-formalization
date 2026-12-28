import PyLean.TextLibs.Rt.Opt2Wrong
import PyLean.TextLibs.Rt.Path3Wrong
import PyLean.TextLibs.Rt.TarballWrong

/-! Entries of the later functions whose bodies run on actual values (world of Val.lean); the difftest is textlibs_values_x.py. -/

set_option maxRecDepth 100000
namespace PyLean.TextLibs

def rtEntries2 : List Entry := [
  { id := "rt-optparse-option-titles", pyFile := "Lib/optparse.py", pyFns := ["HelpFormatter.format_option_strings"]
    statement := "format_option_strings(option): the short and the long option strings of the option with ', ' between two, the short ones first if short_first is true, else behind the long ones. If the option has a type, each string has behind it what the format of its kind has between its two places, and the metavar, or if this is None or empty the dest in upper case. Nothing changes."
    source := "Lib/optparse.py:330-347", status := .proven
    prop := ``Rt.TitlesReal, thm := some ``Rt.titlesReal_proven
    notes := "short_first is None or any bool, int or text and counts by its truth, so the defaults 1 and 0 are in; the dest is needed only for an option with a type and without a metavar, so -h, whose dest is None, is in. The type and the metavar are None or a text; a dest that is written in upper case has only ASCII letters; the formats are two %s with a text without % between them. takes_value is its mirrored body. This replaces the limits of rt-optparse-option-strings. Wrong functions that give another result, each refuted on actual values: titles_wrong (5). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_x.py." },
  { id := "rt-optparse-store-strings", pyFile := "Lib/optparse.py", pyFns := ["HelpFormatter.store_option_strings"]
    statement := "store_option_strings(parser): afterwards option_strings has for each option of the parser and of its groups the text of format_option_strings, and for every other option what it had. Let e be the greatest of 0 and the column where such a text ends, if an option of the parser is written one indent further in than now and one of a group two. The help position is e + 2, but at most max_help_position; the help width is the rest of the width behind it, but at least 11. No other attribute of an object changes, current_indent and level among them."
    source := "Lib/optparse.py:312-328", status := .proven
    prop := ``Rt.StoreReal, thm := some ``Rt.storeReal_proven
    notes := "The numbers are ints; the text of each option is that of rt-optparse-option-titles, with its limits; an option may be there twice. indent, dedent and format_option_strings are their mirrored bodies. Wrong functions that give another result, each refuted on actual values: store_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_x.py." },
  { id := "rt-pathlib-parents-item", pyFile := "Lib/pathlib/__init__.py", pyFns := ["_PathParents.__getitem__"]
    statement := "parents[i] for a path with n names: for 0 <= i < n the path of the same drive and root with the names without the last i + 1; for -n <= i < 0 the same as parents[i + n]; for other ints IndexError with the number. parents[a:b:c] is a tuple: its item number j is parents[start + j * step] as long as this place is inside, where start and stop are those that the documentation of slices gives, and a step 0 is ValueError. Nothing changes."
    source := "Lib/pathlib/__init__.py:66-75", status := .proven
    prop := ``Rt.ParentsReal, thm := some ``Rt.parentsReal_proven
    notes := "The index is an int or a slice of ints and None; an object with __index__ is out. A path that is made is written with the path it comes from, its drive, root and names; what _from_parsed_parts does with them is an entry of its own. Wrong functions that give another result, each refuted on actual values: parents_wrong (5). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_x.py." },
  { id := "rt-pathlib-absolute", pyFile := "Lib/pathlib/__init__.py", pyFns := ["Path.absolute"]
    statement := "absolute() on POSIX: a path one of whose texts begins with / is given back itself. Any other one gives a path with the root of the current directory (/ or //) and the names of that directory, and behind them the parts of the path as they are; a part .. stays. Nothing changes."
    source := "Lib/pathlib/__init__.py:1093-1121", status := .proven
    prop := ``Rt.AbsoluteReal, thm := some ``Rt.absoluteReal_proven
    notes := "POSIX: the drive is empty, and a path has a root just if one of its texts begins with /. The current directory is a text of one or two slashes and of names, not empty and not '.', with one / between two, as os.getcwd gives it. is_absolute is its mirrored body. Wrong functions that give another result, each refuted on actual values: absolute_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_x.py." },
  { id := "rt-pathlib-expanduser", pyFile := "Lib/pathlib/__init__.py", pyFns := ["Path.expanduser"]
    statement := "expanduser() on POSIX: a path with a root, or whose first part does not begin with ~, is given back itself. For a first part ~u: RuntimeError if no home directory is known for u or its text begins with ~; else the path with the root and the names of the home directory (without empty ones and '.'), and behind them the other parts of the path. A home of slashes only, or an empty one, counts as /; slashes at its end make no difference. Nothing changes."
    source := "Lib/pathlib/__init__.py:1442-1454", status := .proven
    prop := ``Rt.UserReal, thm := some ``Rt.userReal_proven
    notes := "os.path.expanduser is a function from user names to home directories: any one; that it takes HOME or the password database is not said here. _parse_path is its mirrored body, and splitroot the model of posixpath. POSIX. Wrong functions that give another result, each refuted on actual values: user_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_x.py." },
  { id := "rt-shutil-make-tarball", pyFile := "Lib/shutil.py", pyFns := ["_make_tarball"]
    statement := "_make_tarball(base, dir, compress, dry_run, owner, group, root_dir): a compress that is none of None, gzip, bzip2, xz, zst, or that this Python lacks, is a ValueError with its text, before anything is done. Else the archive is base.tar, with .gz, .bz2, .xz or .zst behind it. If the directory of this name (what stands before its last slash, / for a file in the root) is not empty and not there, it is made. Then the archive is opened with 'w|' and the ending without its dot, dir under root_dir is added under the name dir with a filter that has the ids of the owner and the group, and it is closed; in this order, once each, and with a true dry_run nothing of it. The result is the name, or with a root_dir its normal absolute path."
    source := "Lib/shutil.py:1003-1073", status := .proven
    prop := ``Rt.TarballReal, thm := some ``Rt.tarballReal_proven
    notes := "base, dir and root_dir are texts, and the directory of base has no slash at its end (one like d//b is out, the difftest has it). No logger. Which directories are there, the ids and the current directory are parameters; an error of tarfile, of makedirs or of a missing user is not in this statement. What tarfile writes and what the filter does are entries of their own. The normal path is that of rt-shutil-destinsrc (norm). Wrong functions that give another result, each refuted on actual values: tarball_wrong (5). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_x.py." }]
end PyLean.TextLibs
