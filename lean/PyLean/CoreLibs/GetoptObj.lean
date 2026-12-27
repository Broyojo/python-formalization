import PyLean.Registry
import PyLean.CoreLibs.GetoptObj.Rows

/-! Registry for Lib/getopt.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.GetoptObj

open PyLean.Registry

private def limits : String :=
  "Items of args and longopts are strings or any other objects; a test on such an object may raise. Scope limits: args is a list or tuple and shortopts a string, as documented; an object that is no string has no side effects when it is looked at and does not pass for an option; no message catalogue is installed, so gettext returns its argument; the options are modelled as the value returned, not what the list opts that a caller passes to do_shorts or do_longs holds after an exception. difftest/corelibs_getopt_diff.py."

def entries : List Entry := [
  { id := "getopt-error-init", pyFile := "Lib/getopt.py"
    pyFns := ["GetoptError.__init__"]
    statement := "For any objects and any subclass, whose __setattr__ may raise: msg is set, then opt ('' if not given), then Exception.__init__ gets both, so args is (msg, opt); the first exception ends it before the later steps. Exact; four wrong functions are refuted."
    source := "Lib/getopt.py:39-42", status := .proven
    prop := ``InitRow, thm := some ``initRow_proven },
  { id := "getopt-short-has-arg", pyFile := "Lib/getopt.py"
    pyFns := ["short_has_arg"]
    statement := "For every letter and shortopts: the first place of the letter counts; False if no colon follows, True for one, '?' for two or more; a colon, or a letter that is not there, is GetoptError 'option -X not recognized' with opt X. Exact; three wrong functions are refuted."
    source := "Lib/getopt.py:220-228", status := .proven
    prop := ``ShortHasRow, thm := some ``shortHasRow_proven, notes := limits },
  { id := "getopt-long-has-args", pyFile := "Lib/getopt.py"
    pyFns := ["long_has_args"]
    statement := "For every opt and list of long options: the first item whose startswith raises ends it. Else an exact 'opt' gives (False, opt), then 'opt=' (True, opt), then 'opt=?' ('?', opt); else no name with this prefix is 'option --X not recognized'; one gives its kind and its name without '=' or '=?'; two or more give 'option --X not a unique prefix; possible options: ' and all of them in order, joined by ', '. Exact; four wrong functions are refuted."
    source := "Lib/getopt.py:177-202", status := .proven
    prop := ``LongHasRow, thm := some ``longHasRow_proven, notes := limits },
  { id := "getopt-do-longs", pyFile := "Lib/getopt.py"
    pyFns := ["do_longs"]
    statement := "For every text after '--', longopts and args: the text is split at its first '='; the name goes through long_has_args, whose exception passes on; a value for an option without argument is 'option --NAME must not have an argument'; a required argument without '=' is the next item, '' if that is false (its truth may raise), or 'option --NAME requires argument' if there is none; an optional argument without '=' is ''. The pair ('--' + full name, value) is added to opts. Exact; four wrong functions are refuted."
    source := "Lib/getopt.py:155-172", status := .proven
    prop := ``LongsRow, thm := some ``longsRow_proven, notes := limits },
  { id := "getopt-do-shorts", pyFile := "Lib/getopt.py"
    pyFns := ["do_shorts"]
    statement := "For every text after '-', shortopts and args: letters without argument give ('-x', '') one by one; the first letter with an argument takes the rest of the text; if there is no rest, a required argument is the next item, any object, or 'option -x requires argument' if there is none, and an optional one is ''; an unknown letter raises, whatever was read before it. Exact; three wrong functions are refuted."
    source := "Lib/getopt.py:204-218", status := .proven
    prop := ``ShortsRow, thm := some ``shortsRow_proven, notes := limits },
  { id := "getopt-getopt", pyFile := "Lib/getopt.py"
    pyFns := ["getopt"]
    statement := "For every args, shortopts and longopts (a string is one name; iterating anything else may raise): option words are read from the left by do_longs and do_shorts until an item that does not start with '-' or is '-', which stays, or '--', which is dropped, or the end; the first exception passes on. The result is the options in order and the items left. Exact; four wrong functions are refuted."
    source := "Lib/getopt.py:49-92", status := .proven
    prop := ``GetoptRow, thm := some ``getoptRow_proven, notes := limits },
  { id := "getopt-gnu-getopt", pyFile := "Lib/getopt.py"
    pyFns := ["gnu_getopt"]
    statement := "For every args, shortopts, longopts and environment: '-' at the front of shortopts, else '+', is dropped and sets the mode, else a non-empty POSIXLY_CORRECT does. Items that are no option are passed over and returned in order, with those after '--'. In the mode of '+' and POSIXLY_CORRECT the first of them ends the search; in that of '-' those passed over go into opts as (None, items) when the next option word comes. Exact; four wrong functions are refuted."
    source := "Lib/getopt.py:94-153", status := .proven
    prop := ``GnuRow, thm := some ``gnuRow_proven, notes := limits },
  { id := "getopt-reads-syntax", pyFile := "Lib/getopt.py"
    pyFns := ["getopt", "gnu_getopt"]
    statement := "For any declared letters and any long options with different names without '=': options written as documented (-abc, -abcVALUE, -abc VALUE, --name, --name=VALUE, --name VALUE, optional arguments in the same word, long names abbreviated to a unique prefix), in any number and mixture, come back from getopt in order with full names and values, together with the items after them or after '--'. gnu_getopt gives the same with other items between them, which it returns in order."
    source := "docstrings Lib/getopt.py:50-72 and :95-107; Doc/library/getopt.rst", status := .proven
    prop := ``SyntaxLaw, thm := some ``syntaxLaw_proven
    notes := "No word of short options may begin with the letter '-', since that would be a long option." },
  { id := "getopt-abbreviations", pyFile := "Lib/getopt.py"
    pyFns := ["long_has_args"]
    statement := "For long options with different names without '=', and a prefix p without '=': long_has_args returns (kind, n) exactly if n is declared with this kind, p begins n, and p is n or begins no other name; and it says 'not recognized' exactly if p begins no name."
    source := "Doc/library/getopt.rst (long options can be abbreviated to a unique prefix)", status := .proven
    prop := ``Abbreviations, thm := some ``abbreviations_proven },
  { id := "getopt-modes", pyFile := "Lib/getopt.py"
    pyFns := ["getopt", "gnu_getopt"]
    statement := "gnu_getopt with '+' at the front of shortopts, or with POSIXLY_CORRECT and no sign, is getopt for the rest of shortopts. With '-' it raises what the default mode raises, and else its options without the (None, items) are those of the default mode, and those items, joined, with the rest are its arguments."
    source := "docstring Lib/getopt.py:95-107; Doc/library/getopt.rst", status := .proven
    prop := ``ModesLaw, thm := some ``modesLaw_proven
    notes := "The first part assumes that an item that is no string behaves alike under startswith and slicing; nothing is assumed if all items are strings." },
  { id := "getopt-older-model", pyFile := "Lib/getopt.py"
    pyFns := ["getopt"]
    statement := "For strings and no long options this getopt is the one that the models of base64's and quopri's main use (Cli/Getopt.lean): the same options and rest, and the same text in the error."
    source := "invariant: two models of one function", status := .proven
    prop := ``Bridge, thm := some ``bridge_proven }
]

end PyLean.CoreLibs.GetoptObj
