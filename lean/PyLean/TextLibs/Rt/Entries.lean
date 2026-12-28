import PyLean.Registry
import PyLean.TextLibs.Rt.Files
import PyLean.TextLibs.Rt.OptWrong
import PyLean.TextLibs.Rt.LogWrong
import PyLean.TextLibs.Rt.WeakWrong
import PyLean.TextLibs.Rt.FrameWrong
import PyLean.TextLibs.Rt.SameWrong
import PyLean.TextLibs.Rt.PathWrong
import PyLean.TextLibs.Rt.AddrWrong
import PyLean.TextLibs.Rt.Record2
import PyLean.TextLibs.Rt.Pickle

/-! Registry entries of the functions that are run on actual values -/

namespace PyLean.TextLibs

open PyLean PyLean.Registry
namespace Rt
open Wk in
/-- The operators of `WeakSet`, for any choice of the items that have weak references -/
def WeakReal : Prop := ∀ weak : Nat → Bool, SubLaw weak (isub weak) ∧ XorLaw weak (ixor weak) ∧ AndLaw weak (iandV weak) ∧ LeLaw weak (le weak) ∧ LtLaw weak (lt weak) ∧ GtLaw weak (gt weak) ∧ EqLaw weak (eqV weak) ∧ GeLaw weak (ge weak) ∧ InterLaw weak (interV weak) ∧ DisjointLaw weak (disjointV weak) ∧ UnionLaw weak (unionV weak)
theorem weakReal_proven : WeakReal := fun _ => ⟨Wk.sub_proven, Wk.xor_proven, Wk.and_proven, Wk.le_proven, Wk.lt_proven, Wk.gt_proven, Wk.eq_proven, Wk.ge_proven, Wk.inter_proven, Wk.disjoint_proven, Wk.union_proven⟩
end Rt

def rtEntries : List Entry := [
  { id := "rt-tar-link-target", pyFile := "Lib/tarfile.py", pyFns := ["TarFile._find_link_target"]
    statement := "For an archive whose members are L: a symbolic link that satisfies C leads to the last member at the place that it means, a hard link to the last one before the link itself whose name has the place of its linkname; if there is none, that is a KeyError with the name, and a hard link that is not of the archive is a ValueError."
    source := "Lib/tarfile.py:3055-3072", status := .proven
    prop := ``Rt.TargetInside, thm := some ``Rt.targetInside_proven
    notes := "The condition C on the link: its target is not empty and has no leading slash, and the member has a folder or its name has no slash (a link in the root of an absolute name is out). Places are the parts of a name with '.' and '..' resolved. normpath is the pure Python fallback of Lib/posixpath.py; that the C function gives the same is an open entry of the posixpath model. rt-tar-link-target-any says what happens without the condition. Wrong functions that give another result, each refuted on actual values: target_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values.py." },
  { id := "rt-zip-from-file-name", pyFile := "Lib/zipfile/__init__.py", pyFns := ["ZipInfo.from_file"]
    statement := "For a file that os.stat finds, with a time that time.localtime takes, from 1980 on: the entry has the name entryName, cut before the first NUL as ZipInfo.__init__ does; a path that is only a root is an IndexError. Nothing else changes."
    source := "Lib/zipfile/__init__.py:624-660", status := .proven
    prop := ``Rt.EntryNames, thm := some ``Rt.entryNames_proven
    notes := "On POSIX, with the path and arcname as texts. os.stat, time.localtime and the clock are steps of the outside world. normpath is the pure Python fallback. Wrong functions that give another result, each refuted on actual values: entry_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values.py." },
  { id := "rt-zip-extract-place", pyFile := "Lib/zipfile/__init__.py", pyFns := ["ZipFile._extract_member"]
    statement := "For the entry i and the directory t: with _ignore_invalid_names a name with a root or with a part .. gives None and nothing is done; if no part names something and the name does not end with a slash, it is None with that attribute and else ValueError. Any other entry that is extracted goes to the normal path of t with the parts of the name behind it, and this path is given back; for a directory that is there already nothing more happens."
    source := "Lib/zipfile/__init__.py:1918-1975", status := .proven
    prop := ``Rt.ExtractPlace, thm := some ``Rt.extractPlace_proven
    notes := "On POSIX. The file system is a set of steps that may fail; the statement is about the path and which steps run. normpath is the pure Python fallback. Wrong functions that give another result, each refuted on actual values: extract_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values.py." },
  { id := "rt-mailbox-folders", pyFile := "Lib/mailbox.py", pyFns := ["Maildir.list_folders", "MH.list_folders"]
    statement := "For an actual directory, a list of names with what each one is. Maildir.list_folders(): the names behind the dot, for the names in the directory of the mailbox that are a dot and more and are directories. Without that directory it is the exception of os.listdir. Nothing changes. MH.list_folders(): the names in the directory of the mailbox that are directories, with the same exception."
    source := "Lib/mailbox.py:493-500, 1194-1200", status := .proven
    prop := ``Rt.FoldersReal, thm := some ``Rt.foldersReal_proven
    notes := "The disk does not change during the call; symbolic links are what isdir says of them. Wrong functions refuted on actual directories: md_wrong (3), mh_wrong (3). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values.py." },
  { id := "rt-babyl-labels", pyFile := "Lib/mailbox.py", pyFns := ["Babyl.get_labels"]
    statement := "Babyl.get_labels() of a mailbox whose table is there: the labels that some message has and that are none of the seven special ones, each once, in the order that the set has. Nothing changes."
    source := "Lib/mailbox.py:1406-1413", status := .proven
    prop := ``Rt.LabelsReal, thm := some ``Rt.labelsReal_proven
    notes := "The order of a set is arbitrary, so the statement fixes the list up to its order. Wrong functions that give another result, each refuted on actual values: labels_wrong (3). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values.py." },
  { id := "rt-babyl-header", pyFile := "Lib/mailbox.py", pyFns := ["Babyl._pre_mailbox_hook"]
    statement := "Babyl._pre_mailbox_hook(f) of a mailbox whose table is there, for labels that are texts with the bytes enc in UTF-8, writes three lines and ^_ at the end of the new file: BABYL OPTIONS:, Version: 5, and Labels: with the labels of get_labels with commas between. If no label has a line feed, what stands before ^_ are whole lines none of which starts a message (Head, with which mb-babyl-read finds the messages behind it, and no other one); and if none has a comma, the line cut at its commas gives the labels again. Nothing else changes."
    source := "Lib/mailbox.py:1445-1453", status := .proven
    prop := ``Rt.HeaderReal, thm := some ``Rt.headerReal_proven
    notes := "Labels are texts that can be encoded; get_labels is its mirrored body. The labels that _generate_toc reads from a file are bytes and are out: for one of them that is written the call is an AttributeError (mb-babyl-labels). A label with a comma or a line feed is written as it is, and then the part of the statement about reading it again does not hold. Wrong functions that give another result, each refuted on actual values: header_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values.py." },
  { id := "rt-optparse-usage", pyFile := "Lib/optparse.py", pyFns := ["OptionParser.set_usage"]
    statement := "set_usage(u) sets the attribute usage and nothing else: None gives the usual text, SUPPRESS_USAGE gives None, an ASCII text that begins with usage:  in any case gives the rest behind it, and every other ASCII text is taken as it is."
    source := "Lib/optparse.py:1247-1256", status := .proven
    prop := ``Rt.UsageReal, thm := some ``Rt.usageReal_proven
    notes := "Actual values: the steps of the mirrored body mean what Python computes for None, bools, ints of any size, texts, bytes, lists, tuples, dicts and exceptions with their arguments; attributes are those of the objects. u is None, SUPPRESS_USAGE or an ASCII text; gettext gives its argument. Wrong functions that give another result, each refuted on actual values: usage_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-optparse-heading", pyFile := "Lib/optparse.py", pyFns := ["TitledHelpFormatter.format_heading"]
    statement := "The heading on a line, and below it a line of the same length: = at level 0, - at level 1. There is no sign for a deeper level (IndexError), and nothing changes."
    source := "Lib/optparse.py:383-384", status := .proven
    prop := ``Rt.HeadingReal, thm := some ``Rt.headingReal_proven
    notes := "Actual values: the steps of the mirrored body mean what Python computes for None, bools, ints of any size, texts, bytes, lists, tuples, dicts and exceptions with their arguments; attributes are those of the objects. The heading is any text; the level is an int from 0 on. Wrong functions that give another result, each refuted on actual values: heading_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-optparse-dest", pyFile := "Lib/optparse.py", pyFns := ["Option._check_dest"]
    statement := "_check_dest(): a dest that is given stays. If there is none and the option stores something, it is the first long option string without its --, with _ for -; without a long one it is the character of the first short one. Else it stays None."
    source := "Lib/optparse.py:658-671", status := .proven
    prop := ``Rt.DestReal, thm := some ``Rt.destReal_proven
    notes := "Actual values: the steps of the mirrored body mean what Python computes for None, bools, ints of any size, texts, bytes, lists, tuples, dicts and exceptions with their arguments; attributes are those of the objects. The long option strings begin with '--' and the short ones are '-' and a character, as _set_opt_strings lets through; dest is None or a text. Wrong functions that give another result, each refuted on actual values: dest_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-optparse-text", pyFile := "Lib/optparse.py", pyFns := ["HelpFormatter._format_text"]
    statement := "_format_text(t) is textwrap.fill of the text for a line of width - current_indent characters, but at least 11, where each line begins with current_indent spaces. Nothing changes."
    source := "Lib/optparse.py:240-251", status := .proven
    prop := ``Rt.TextReal, thm := some ``Rt.textReal_proven
    notes := "Actual values: the steps of the mirrored body mean what Python computes for None, bools, ints of any size, texts, bytes, lists, tuples, dicts and exceptions with their arguments; attributes are those of the objects. textwrap.fill is the model of textwrap in this registry, run on the actual text. Wrong functions that give another result, each refuted on actual values: text_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-optparse-formatter-init", pyFile := "Lib/optparse.py", pyFns := ["HelpFormatter.__init__"]
    statement := "HelpFormatter.__init__(inc, maxPos, width, short_first) for ints and a width that is an int or None (COLUMNS or 80, less 2): the help begins at the column maxPos, but 20 before the right end if that is less, and that not before two indents. The other attributes have their first values; option_strings is a new empty dict; no other object changes."
    source := "Lib/optparse.py:185-208", status := .proven
    prop := ``Rt.InitReal, thm := some ``Rt.initReal_proven
    notes := "Actual values: the steps of the mirrored body mean what Python computes for None, bools, ints of any size, texts, bytes, lists, tuples, dicts and exceptions with their arguments; attributes are those of the objects. COLUMNS is absent or a text; the formatter is an object that was there before. Wrong functions that give another result, each refuted on actual values: init_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-optparse-num", pyFile := "Lib/optparse.py", pyFns := ["_parse_num"]
    statement := "_parse_num(t, int) for a text of ASCII letters and digits: behind 0x or 0X it counts hexadecimal digits, behind 0b or 0B binary ones, where none at all are zero, behind 0o or 0O octal ones, behind another 0 octal ones, the 0 with them, and else decimal ones, up to the 4300 that int allows."
    source := "Lib/optparse.py:387-398", status := .proven
    prop := ``Rt.NumReal, thm := some ``Rt.numReal_proven
    notes := "Actual values: the steps of the mirrored body mean what Python computes for None, bools, ints of any size, texts, bytes, lists, tuples, dicts and exceptions with their arguments; attributes are those of the objects. Out of the statement: a text with a sign, a '_' or a space, and '0b' before another '0b' or '0B' (there int(val, 2) takes the second prefix, so '0b0b1' is 1); the model has them and the difftest runs them. The type is int; the difftest compares the class of an error only, since the text of int's error is not modelled. Wrong functions that give another result, each refuted on actual values: num_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-optparse-set-opt-strings", pyFile := "Lib/optparse.py", pyFns := ["Option._set_opt_strings"]
    statement := "_set_opt_strings(opts) for an option whose two lists are the objects a and b. If every text is a short or a long option string, the short ones come behind what is in the first list and the long ones behind that of the second, in their order, and nothing else changes. Else the first text that is neither is an OptionError about this text; the ones before it have been stored."
    source := "Lib/optparse.py:575-594", status := .proven
    prop := ``Rt.SetOptReal, thm := some ``Rt.setOptReal_proven
    notes := "Actual values: the steps of the mirrored body mean what Python computes for None, bools, ints of any size, texts, bytes, lists, tuples, dicts and exceptions with their arguments; attributes are those of the objects. The option strings are texts. Wrong functions that give another result, each refuted on actual values: set_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-optparse-option-strings", pyFile := "Lib/optparse.py", pyFns := ["HelpFormatter.format_option_strings"]
    statement := "format_option_strings(option): the short and the long option strings, the short ones first if short_first is true, with ,  between two. If the option has a type, each has behind it the text between the two places of its format (d1 for the short ones and d2 for the long ones) and the metavar, or without a metavar the dest in upper case (an ASCII text). Nothing changes."
    source := "Lib/optparse.py:330-347", status := .proven
    prop := ``Rt.StringsReal, thm := some ``Rt.stringsReal_proven
    notes := "Actual values: the steps of the mirrored body mean what Python computes for None, bools, ints of any size, texts, bytes, lists, tuples, dicts and exceptions with their arguments; attributes are those of the objects. The two formats are '%s', a text without '%', and '%s', as they are by default and after set_short_opt_delimiter and set_long_opt_delimiter. Wrong functions that give another result, each refuted on actual values: strings_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-optparse-format-option", pyFile := "Lib/optparse.py", pyFns := ["HelpFormatter.format_option"]
    statement := "format_option(option) for option strings opts that store_option_strings has stored, with the help at the column p and an indent of c: the option strings begin at the column c. If at least two columns are left before p, the help begins on the same line at p, else it begins on the next line; every further line of it begins at p. The help is what expand_default makes of the option's help, wrapped by textwrap.wrap to help_width; if that has no line (a help of white space only) it is an IndexError. Without a help the line with the option strings is all, with the spaces up to p if there is room for them. Nothing changes."
    source := "Lib/optparse.py:276-310", status := .proven
    prop := ``Rt.OptionReal, thm := some ``Rt.optionReal_proven
    notes := "Actual values: the steps of the mirrored body mean what Python computes for None, bools, ints of any size, texts, bytes, lists, tuples, dicts and exceptions with their arguments; attributes are those of the objects. The option strings are a text that is not empty and does not end with a line end. expand_default is run as its mirrored body, and textwrap.wrap is the model of this registry. Wrong functions that give another result, each refuted on actual values: option_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-weakset-operators", pyFile := "Lib/_weakrefset.py", pyFns := ["WeakSet.__isub__", "WeakSet.__iand__", "WeakSet.__ixor__", "WeakSet.issubset", "WeakSet.__lt__", "WeakSet.issuperset", "WeakSet.__gt__", "WeakSet.__eq__", "WeakSet.intersection", "WeakSet.union", "WeakSet.isdisjoint"]
    statement := "For actual sets, whose order is arbitrary, by which items are in them. self -= other takes away the items of other (all of them if other is self); up to the first that cannot be referred to, which is a TypeError. self &= other keeps the items that are in both. If the loop meets an item that cannot be referred to, it is a TypeError and all stay. self ^= other keeps and takes the items that are in one of the two only; at a TypeError all stay. <= is whether each item of self is in other; a TypeError if the loop meets an item that cannot be referred to. < is whether each item of self is in other and one of other is not in self; > is that turned round. issuperset looks at the items of other in their order: the first that is not in self gives False, or TypeError if it cannot be referred to; if there is none it is True. == is whether both WeakSets have the same items; for another iterable it is NotImplemented. intersection is a new WeakSet with the items that are in both; an item to which there is no weak reference is in no WeakSet. union is a new WeakSet with the items of both. isdisjoint is whether no item is in both."
    source := "Lib/_weakrefset.py:86-91, 93-94, 99-101, 103-104, 107-108, 110-111, 114-115, 117-120, 130-135, 137-138, 141-142", status := .proven
    prop := ``Rt.WeakReal, thm := some ``Rt.weakReal_proven
    notes := "Assumed: an item is a number, and equal items are one number; hash and == of the items raise nothing; no item dies during the call; the other operand is a WeakSet or the list of what an iterable gives; weak says which items can be referred to. Builtin sets are lists without copies, and nothing is said about their order. WeakSet(items) is a new set to which the mirrored add adds each item. The loop of set.__iand__ and <= ends when all items of the set are found (Objects/setobject.c:1762-1778), so an item behind them that cannot be referred to is no error. A reference with the callback _remove and one without it are one value here (ws-changes has which one is made). So this does not show that after &= data has the references of the generator, which have no callback (Objects/setobject.c:1762-1778 adds the key of the iterable), and that nothing takes them out of data when their items die later. Wrong functions refuted on actual sets: sub_wrong (4), and_wrong (4), xor_wrong (4), le_wrong (5), lt_wrong (3), ge_wrong (4), gt_wrong (3), eq_wrong (3), inter_wrong (3), union_wrong (3), disjoint_wrong (3). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-logging-internal-frame", pyFile := "Lib/logging/__init__.py", pyFns := ["_is_internal_frame"]
    statement := "_is_internal_frame(frame) on POSIX, where normcase gives the path as it is: True if the file of the code is _srcfile, or if importlib and _bootstrap stand somewhere in its name, else False. Nothing changes."
    source := "Lib/logging/__init__.py:194-199", status := .proven
    prop := ``Rt.InternalReal, thm := some ``Rt.internalReal_proven
    notes := "co_filename is a text; POSIX. Wrong functions that give another result, each refuted on actual values: internal_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-logging-percent-valid", pyFile := "Lib/logging/__init__.py", pyFns := ["PercentStyle.validate"]
    statement := "validate() of a % style passes an ASCII format just if a field stands somewhere in it: %(name), then flags of #0+ -, a width (* or digits, or none), a precision (. and * or digits, or none) and a letter of a conversion, large or small, or %. Else it is the ValueError that names the format and the sign of the style. What stands around the field, such as a bad field, is not looked at. Nothing changes."
    source := "Lib/logging/__init__.py:455-458", status := .proven
    prop := ``Rt.PercentReal, thm := some ``Rt.percentReal_proven
    notes := "The specification is a grammar. Formats that are not ASCII are out, since \\w and re.IGNORECASE take more letters there. The search of validation_pattern is a direct matcher, compared with re by the difftest. Wrong functions that give another result, each refuted on actual values: percent_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-logging-valid-ident", pyFile := "Lib/logging/config.py", pyFns := ["valid_ident"]
    statement := "valid_ident(t) for an ASCII text is True if it is a name of letters, digits and _ that does not begin with a digit. One line end behind it is let through as well, as $ of the pattern does. Else it is the ValueError with the repr of the text."
    source := "Lib/logging/config.py:298-302", status := .proven
    prop := ``Rt.IdentReal, thm := some ``Rt.identReal_proven
    notes := "Texts that are not ASCII are out: with re.I the class [a-z] takes a few of them. Wrong functions that give another result, each refuted on actual values: ident_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-logging-priority", pyFile := "Lib/logging/handlers.py", pyFns := ["SysLogHandler.encodePriority"]
    statement := "encodePriority(f, p) for a facility and a priority that are numbers or names of the tables. For numbers that are not negative its bits are those of the priority, and those of the facility three places further up; so for a priority below 8 it is 8 * f + p. A name that is not in its table is a KeyError, of the facility first. Nothing changes."
    source := "Lib/logging/handlers.py:964-975", status := .proven
    prop := ``Rt.PriorityReal, thm := some ``Rt.priorityReal_proven
    notes := "facility_names and priority_names are any dicts from texts to ints. Negative ints are in the model and the difftest, but the statement is silent on them. Wrong functions that give another result, each refuted on actual values: priority_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-logging-buffering", pyFile := "Lib/logging/__init__.py", pyFns := ["BufferingFormatter.format"]
    statement := "format(records) for a list of records whose texts linefmt.format gives (F): the texts one after the other, with what formatHeader gives for the list before them and what formatFooter gives behind; for no records it is '', and header and footer are not asked for. With the two methods of the class itself, which give '', it is the texts only."
    source := "Lib/logging/__init__.py:762-772", status := .proven
    prop := ``Rt.BuffReal, thm := some ``Rt.buffReal_proven
    notes := "The format method of linefmt gives a text for each record and changes nothing. Wrong functions that give another result, each refuted on actual values: buff_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-logging-exception-text", pyFile := "Lib/logging/__init__.py", pyFns := ["Formatter.formatException"]
    statement := "formatException((type, value, tb)) is the text X that traceback.print_exception(type, value, tb) writes, without the one line end at its end; if it does not end with one, it is that text. No object that was there changes."
    source := "Lib/logging/__init__.py:658-675", status := .proven
    prop := ``Rt.ExceptionReal, thm := some ``Rt.exceptionReal_proven
    notes := "What traceback.print_exception writes is a parameter; it has entries of its own. Wrong functions that give another result, each refuted on actual values: exception_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-logging-format", pyFile := "Lib/logging/__init__.py", pyFns := ["Formatter.format"]
    statement := "format(record): the text of formatMessage for the record whose message is now the message and, if the format uses the time, whose asctime is now the time; below it the text of the exception, if there is one that is not empty: the one in exc_text, or, if that is None or empty and exc_info is true, that of formatException, which then stays in exc_text; below that stack_info if it is a text that is not empty. No other attribute changes. exc_text and stack_info are None or a text; formatStack gives its argument, as that of the class does."
    source := "Lib/logging/__init__.py:699-729", status := .proven
    prop := ``Rt.FormatReal, thm := some ``Rt.formatReal_proven
    notes := "Where a text goes 'below' another: a line end comes between them if the first does not end with one. getMessage, formatTime, formatMessage and formatException are methods that a subclass can override: what they give is a parameter, and they change nothing. The record is another object than the formatter. Wrong functions that give another result, each refuted on actual values: format_wrong (5). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-logging-make-pickle", pyFile := "Lib/logging/handlers.py", pyFns := ["SocketHandler.makePickle"]
    statement := "makePickle(record): four bytes and then t, where the four bytes are, the highest first, the length of t, and t is the pickle of a new dict: msg is the whole message in it, args and exc_info are None, there is no message, and every other attribute of the record is as in the record. If exc_info is true, the record was formatted first, and its attributes are those after that; else the record is as before. A pickle of 2**32 bytes or more is a struct.error."
    source := "Lib/logging/handlers.py:654-674", status := .proven
    prop := ``Rt.PickleReal, thm := some ``Rt.pickleReal_proven
    notes := "Here N is 2**32. Parameters: what pickle.dumps(d, 1) gives for a dict, the text of getMessage(), and what self.format(record), which can be overridden, does to the attributes of the record; none of them raises or changes another object. exc_info is None, a bool or a tuple. In the difftest the parameters are the real ones, and the dict that the body pickles is compared with what pickle.loads gives of the real bytes; the times of the record are ints there. Wrong functions that give another result, each refuted on actual values: pickle_wrong (5). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-shutil-basename", pyFile := "Lib/shutil.py", pyFns := ["_basename"]
    statement := "_basename(p) for a text on POSIX: the last name of the path, without the separators behind it. p is a part a that ends with a separator or is empty, the name r without a separator, and separators only; if there is no name, there is nothing before the separators."
    source := "Lib/shutil.py:865-881", status := .proven
    prop := ``Rt.BaseReal, thm := some ``Rt.baseReal_proven
    notes := "Each text has such parts (base_all). The path is a str. Wrong functions that give another result, each refuted on actual values: base_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-shutil-destinsrc", pyFile := "Lib/shutil.py", pyFns := ["_destinsrc"]
    statement := "_destinsrc(src, dst) is whether the real place of dst is that of src or lies under it: the names of the real path of src are the first ones of that of dst. realpath gives an absolute path of names; which links there are is not looked at. So /a/bc is not in /a/b."
    source := "Lib/shutil.py:953-960", status := .proven
    prop := ``Rt.InsideReal, thm := some ``Rt.insideReal_proven
    notes := "realpath is a parameter that gives '/' with names between slashes. A real path with two slashes at its start is out. Wrong functions that give another result, each refuted on actual values: inside_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-traceback-exc-type-str", pyFile := "Lib/traceback.py", pyFns := ["TracebackException.exc_type_str"]
    statement := "exc_type_str: None if there is no exception type; the qualified name for a type of __main__ or builtins; else the module, a dot and the qualified name, where a module that is None or an int is written <unknown>. Nothing changes."
    source := "Lib/traceback.py:1333-1342", status := .proven
    prop := ``Rt.Fr.TypeReal, thm := some ``Rt.Fr.typeReal_proven
    notes := "The qualified name is a text; the module is a text, None or an int. Wrong functions that give another result, each refuted on actual values: type_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-traceback-code-position", pyFile := "Lib/traceback.py", pyFns := ["_get_code_position"]
    statement := "_get_code_position(code, i), where co_positions() gives the items of l, one for each code unit of two bytes: four Nones for a negative index, else the item of the unit in which the byte i lies; behind the last one StopIteration. No object changes."
    source := "Lib/traceback.py:471-475", status := .proven
    prop := ``Rt.Fr.PositionReal, thm := some ``Rt.Fr.positionReal_proven
    notes := "co_positions() is a list of any items, known in advance. Wrong functions that give another result, each refuted on actual values: pos_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-traceback-set-lines", pyFile := "Lib/traceback.py", pyFns := ["FrameSummary._set_lines"]
    statement := "_set_lines(): if _lines is None and both line numbers are ints, _lines becomes the lines from lineno to end_lineno, each with one line end, in place of its own white space (one line end alone if end_lineno is smaller). A line is that of linecache for the file name; if that is empty or white space, there is a code object, and the file name begins with <, it is the line of the code object. Nothing else changes. If _lines is there, or a line number is None, nothing changes at all."
    source := "Lib/traceback.py:391-404", status := .proven
    prop := ``Rt.Fr.LinesReal, thm := some ``Rt.Fr.linesReal_proven
    notes := "linecache is a parameter: any function from lines to texts. White space is what str.rstrip takes away (rstrip_is). The file name is a text. Wrong functions that give another result, each refuted on actual values: lines_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-traceback-line", pyFile := "Lib/traceback.py", pyFns := ["FrameSummary.line"]
    statement := "line: with _lines a text x ++ r, in which x has no line end and r is empty or begins with one, it is x without the white space at both ends, and nothing changes. With _lines None and a line number None it is None. Else _set_lines() first sets _lines; then it is line lineno without the white space at both ends (that of the file, or that of the code object as in _set_lines), or '' if end_lineno is smaller, provided that a line of linecache has a line end at its end only."
    source := "Lib/traceback.py:421-426", status := .proven
    prop := ``Rt.Fr.LineReal, thm := some ``Rt.Fr.lineReal_proven
    notes := "linecache is a parameter: any function from lines to texts. _set_lines is its mirrored body. Wrong functions that give another result, each refuted on actual values: line_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-traceback-emit", pyFile := "Lib/traceback.py", pyFns := ["_ExceptionPrintContext.emit"]
    statement := "emit(x, margin) for a text x, or for a list of texts: it yields one text for each, in which edge stands before each line, also an empty one, and before what lies behind the last line end if that is not empty; nothing else is changed in it, and nothing else changes. The margin is | if it is None or not given."
    source := "Lib/traceback.py:1079-1090", status := .proven
    prop := ``Rt.Fr.EmitReal, thm := some ``Rt.Fr.emitReal_proven
    notes := "The statement is about texts in which only the line feed ends a line; the model and the difftest have the other line ends too. An iterable is the list of the texts that it gives. Wrong functions that give another result, each refuted on actual values: emit_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-filecmp-bytes", pyFile := "Lib/filecmp.py", pyFns := ["_do_cmp"]
    statement := "_do_cmp(p, q): True if the files have the same bytes, else False, and FileNotFoundError if one is not there. The objects that were there are as before."
    source := "Lib/filecmp.py:75-84", status := .proven
    prop := ``Rt.Fr.BytesReal, thm := some ``Rt.Fr.bytesReal_proven
    notes := "The files do not change during the call, and read(8192) gives 8192 bytes or all that are left, as a file on a disk does; other errors than a missing file are out, so both paths are files that open and read take: for a directory CPython raises IsADirectoryError, which the disk of the model does not have. Wrong functions that give another result, each refuted on actual values: bytes_wrong (3). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-filecmp-cmp", pyFile := "Lib/filecmp.py", pyFns := ["cmp"]
    statement := "cmp(p, q, shallow): True just if both files are regular, and they have the same bytes or, with shallow true (or not given), the same size and time. For this the cache must hold for the pair with its two signatures nothing or whether the bytes are the same, as an earlier call leaves it. The cache changes only if the bytes were compared: then it has the answer too, and has lost all others if they were more than 100. No other object that was there changes. A file that is not there is a FileNotFoundError."
    source := "Lib/filecmp.py:30-68", status := .proven
    prop := ``Rt.Fr.SameReal, thm := some ``Rt.Fr.sameReal_proven
    notes := "st_size is the number of bytes, st_mtime an int; the files do not change during the call. _sig and _do_cmp are their mirrored bodies. That a changed file with the old size and time is not noticed by the cache is documented; the condition on the cache leaves it out. Wrong functions that give another result, each refuted on actual values: same_wrong (5). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-pathlib-suffixes", pyFile := "Lib/pathlib/__init__.py", pyFns := ["PurePath.suffixes"]
    statement := "suffixes for the name t of a path. A name is some dots, a first piece, and pieces with a dot before each, where no piece has a dot in it, and there are no more pieces if the first is empty (so all dots at the beginning are in the first part). The result is the list of the pieces after the first, each with its dot; so what stands before the suffixes is the dots and the first piece. Nothing changes."
    source := "Lib/pathlib/__init__.py:471-477", status := .proven
    prop := ``Rt.SuffixesReal, thm := some ``Rt.suffixesReal_proven
    notes := "Each name has such parts (suffixes_all). The name is the attribute name of the path, which has an entry of its own. Wrong functions that give another result, each refuted on actual values: suffixes_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-pathlib-parse-pattern", pyFile := "Lib/pathlib/__init__.py", pyFns := ["PurePath._parse_pattern"]
    statement := "_parse_pattern(cls, p) for a text on POSIX. p is pieces without /, with a / between two. If the first is empty and there are more, p begins with /: NotImplementedError. If each piece is empty or .: ValueError with the repr of the text. Else the list of the other pieces in their order, and '' behind them if the last piece is empty, that is, if p ends with /. Nothing changes."
    source := "Lib/pathlib/__init__.py:304-326", status := .proven
    prop := ``Rt.PatternReal, thm := some ``Rt.patternReal_proven
    notes := "Each text has such parts (glued_all). POSIX. Wrong functions that give another result, each refuted on actual values: pattern_wrong (4). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-pathlib-as-uri", pyFile := "Lib/pathlib/__init__.py", pyFns := ["PurePath.as_uri"]
    statement := "as_uri() on POSIX for a path with the text p: if none of the texts that it was made from begins with /, ValueError. Else file:// and a text that stands, by RFC 3986, for the bytes that os.fsencode gives for p (fs p), in which only letters, digits, _ . - ~ / and %XX stand, with %XX just for the bytes that are none of these characters; so there is only one such text. Nothing changes."
    source := "Lib/pathlib/__init__.py:522-545", status := .proven
    prop := ``Rt.UriReal, thm := some ``Rt.uriReal_proven
    notes := "The specification is the inverse, unquote, and unquote_one says that it fixes the text. POSIX, where the drive is empty. The text of the path is its attribute str; is_absolute is its mirrored body; the encoding of os.fsencode is a parameter, and a text that it cannot encode is out. The warning of the deprecation is not modelled. Wrong functions that give another result, each refuted on actual values: uri_wrong (5). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-addresslist-operators", pyFile := "Lib/email/_parseaddr.py", pyFns := ["AddressList.__add__", "AddressList.__iadd__", "AddressList.__sub__", "AddressList.__isub__"]
    statement := "a + b: a new AddressList with the addresses of a and behind them those of b that are not in a, in their order; an address that is twice in b stays twice. a += b: behind the addresses of a come those of b that are not in a, each once, at its first place. a - b: a new AddressList with the addresses of a that are not in b, in their order. a -= b: for each address of b only one equal one goes from a, the first that is left. So an address that is twice in a and once in b stays once, while a - b has none of it. No other AddressList changes, unless it has the same list object as the a of += or -=."
    source := "Lib/email/_parseaddr.py:530-537, 539-544, 546-552, 554-559", status := .proven
    prop := ``Rt.Ad.ListsReal, thm := some ``Rt.Ad.listsReal_proven
    notes := "An address is a pair of texts. For += and -= the two operands have two list objects; for one list object the model and the difftest have it, with an iterator that sees the list change, but the statement does not. The comments of the source call these operators set union and set difference: for lists with an address twice, a -= b and a - b give different lists, and so do a += b and a + b. Wrong functions refuted on actual lists, among them each operator in the place of the other: add_wrong (3), sub_wrong (3), iadd_wrong (3), isub_wrong (3). Compared with CPython 3.15.2 on real arguments by difftest/textlibs_values_v.py." },
  { id := "rt-tar-link-target-any", pyFile := "Lib/tarfile.py", pyFns := ["TarFile._find_link_target"]
    statement := "The statement of rt-tar-link-target for every link whose target is not empty. Refuted: the directory of the link and an absolute target are joined with '/', so the member /b is not found for the link /a/l to /b."
    source := "Lib/tarfile.py:3055-3072; docs: TarFile.extractfile ('If member is a regular file or a link, an io.BufferedReader object is returned.')", status := .refuted, bug := some "textlibs-tar-absolute-link-target"
    prop := ``Rt.TargetEvery, thm := some ``Rt.targetEvery_refuted
    notes := "Found while the place of a link was stated for actual names." }]
end PyLean.TextLibs
