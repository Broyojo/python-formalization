import PyLean.TextLibs.Pyk.WrongPyk
import PyLean.TextLibs.Cii.Entries
import PyLean.TextLibs.Pyk.WrongPyk1
import PyLean.TextLibs.Pyk.WrongPyk2
import PyLean.TextLibs.Pyk.WrongPyk3
import PyLean.TextLibs.Pyk.WrongPyk4
import PyLean.TextLibs.Pyk.WrongPyk5

/-! Lib/_pyrepl/utils.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def PyreplSpan : Prop := Law PkTheme pkTheme ∧ Law (fun p : V × V × V => PkFromRe p.1 p.2.1 p.2.2) (fun p => pkFromRe p.1 p.2.1 p.2.2) ∧ Law (fun p : V × V × List Int => PkFromToken p.1 p.2.1 p.2.2) (fun p => pkFromToken p.1 p.2.1 p.2.2)
theorem pyreplSpan : PyreplSpan := ⟨law pkTheme_iff, law pkFromRe_iff, law pkFromToken_iff⟩
def PyreplWidths : Prop := Law PkControl pkControl ∧ Law (fun p : Option V × V => PkWidth p.1 p.2) (fun p => pkWidth p.1 p.2) ∧ Law PkLen pkLen ∧ Law (fun p : TextLibs.Bd.T × Option V => PkUnbracket p.1 p.2) (fun p => pkUnbracket p.1 p.2)
theorem pyreplWidths : PyreplWidths := ⟨law pkControl_iff, law pkWidth_iff, law pkLen_iff, law pkUnbracket_iff⟩
def PyreplStyleref : Prop := Law (fun p : V × V × Option V => PkFromTag p.1 p.2.1 p.2.2) (fun p => pkFromTag p.1 p.2.1 p.2.2) ∧ Law (fun p : V × V => PkFromSgr p.1 p.2) (fun p => pkFromSgr p.1 p.2) ∧ Law PkIsPlain pkIsPlain
theorem pyreplStyleref : PyreplStyleref := ⟨law pkFromTag_iff, law pkFromSgr_iff, law pkIsPlain_iff⟩

def pkUtlFrame : String := " Limits: objects and functions of the outside are self, the other objects that are given, and the functions and classes that are named with their calls here. What a body reads of them, sets on them or calls on them is asked, in this order, with its arguments, and the answers may be anything and may be exceptions of any kind, unless a kind is named here. An exception of any step goes on, and what would come after it is not done, unless the entry says something else. An exception is known by its class names and its text. None. at the end of a sentence says what the function gives. "
def pkUtlTried : String := " Difftest: difftest/textlibs_pyreplsmall.py: the real function runs with stand-ins for all these that write down each question and give or raise something made at random. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def pkUtlEntries : List Entry := [
  { id := "pyrepl-span", pyFile := "Lib/_pyrepl/utils.py", pyFns := ["THEME", "Span.from_re", "Span.from_token"]
    statement := "THEME(**kwargs): _colorize.get_theme(**kwargs).syntax, asked anew for each call. Span.from_re(cls, m, group): cls(a, b - 1) for the pair (a, b) that m.span(group) gives. Span.from_token(cls, token, line_len): cls(line_len[token.start[0] - 1] + token.start[1], line_len[token.end[0] - 1] + token.end[1] - 1). The - 1 at the end is left out when token.type is FSTRING_MIDDLE (60) or TSTRING_MIDDLE (63) and token.string ends with '{' or '}'. A line number 0 takes the last member of line_len, and one that line_len does not have is an IndexError."
    source := "Lib/_pyrepl/utils.py:29-56", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.PyreplSpan, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.pyreplSpan
    notes := "Pyk/Model.lean. m.span() gives a tuple of two ints. The type of a token is an int, its string a text, its start and end are tuples of two ints, and line_len is a list of ints. Wrong functions refuted (Pyk/WrongPyk3.lean): pkTheme_wrong1 to 3, pkFromRe_wrong1 to 4, pkFromToken_wrong1 to 5." ++ utFrame ++ whFrame ++ pkUtlFrame ++ pkUtlTried },
  { id := "pyrepl-widths", pyFile := "Lib/_pyrepl/utils.py", pyFns := ["_ascii_control_repr", "str_width", "wlen", "unbracket"]
    statement := "_ascii_control_repr(c): '^' and chr(ord(c) + 64) for a character below 32, '^?' for 127, and None for every other one. A text of another length, None, a number, a list or a tuple is the TypeError of ord(). str_width(c): 1 for a character below 128, a control character too. Else, in this order: 0 when unicodedata.combining(c) is true; 0 when unicodedata.category(c) is 'Cf', but for the soft hyphen U+00AD; 1 when unicodedata.east_asian_width(c) is N, Na, H or A; and else 2. The answer for c is kept, and a later call with the same c gives it without a question. wlen(s): str_width(s) for a text of one character that is not \\x1a. Else the sum of str_width() of all characters, less the lengths of all matches of ESC [ (characters from ' ' to '@') (one from 'A' to '~') from the left that do not overlap, and one more for each \\x1a. So an escape that is not finished counts with its characters. A StopIteration of str_width() in this sum becomes the RuntimeError 'generator raised StopIteration'. unbracket(s, including_content=False): s without the characters \\x01 and \\x02. When including_content is true, s without each part from a \\x01 to the next \\x02 after it, when no newline stands between them; a \\x01 or \\x02 that is in no such part stays."
    source := "Lib/_pyrepl/utils.py:70-113", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.PyreplWidths, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.pyreplWidths
    notes := "Pyk/Model.lean. For str_width() the law takes the answer that the cache has for c, or none. In wlen() str_width() is asked as a function of the outside that gives an int. wlen() and unbracket() take a text. A bytes or bytearray for ord() is not covered. Wrong functions refuted (Pyk/WrongPyk3.lean, Pyk/WrongPyk4.lean): pkControl_wrong1 to 7, pkWidth_wrong1 to 8, pkLen_wrong1 to 6, pkUnbracket_wrong1 to 8." ++ utFrame ++ whFrame ++ pkUtlFrame ++ pkUtlTried },
  { id := "pyrepl-styleref", pyFile := "Lib/_pyrepl/utils.py", pyFns := ["StyleRef.from_tag", "StyleRef.from_sgr", "StyleRef.is_plain"]
    statement := "StyleRef.from_tag(cls, tag, sgr=''): cls(tag=tag, sgr=sgr). StyleRef.from_sgr(cls, sgr): cls() when sgr is false, and else cls(sgr=sgr). is_plain: True when self.tag is None and self.sgr is false, and else False; an empty tag is not None, and then sgr is not read."
    source := "Lib/_pyrepl/utils.py:439-456", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.PyreplStyleref, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.pyreplStyleref
    notes := "Pyk/Model.lean. Wrong functions refuted (Pyk/WrongPyk4.lean, Pyk/WrongPyk5.lean): pkFromTag_wrong1 to 3, pkFromSgr_wrong1 to 4, pkIsPlain_wrong1 to 4." ++ utFrame ++ whFrame ++ pkUtlFrame ++ pkUtlTried }
]
end PyLean.TextLibs
