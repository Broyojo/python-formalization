import PyLean.TextLibs.Asc.WrongAsc
import PyLean.TextLibs.Cp.Entries
import PyLean.TextLibs.Asc.WrongAsc1
import PyLean.TextLibs.Asc.WrongAsc2
import PyLean.TextLibs.Asc.WrongAsc3
import PyLean.TextLibs.Asc.WrongAsc4

/-! Lib/curses/ascii.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def CursesAsciiClasses : Prop := Law AscCode ascCode ∧ Law AscAlnum ascAlnum ∧ Law AscAlpha ascAlpha ∧ Law AscAscii ascAscii ∧ Law AscBlank ascBlank ∧ Law AscCntrl ascCntrl ∧ Law AscDigit ascDigit ∧ Law AscGraph ascGraph ∧ Law AscLower ascLower ∧ Law AscPrint ascPrint ∧ Law AscPunct ascPunct ∧ Law AscSpace ascSpace ∧ Law AscUpper ascUpper ∧ Law AscXdigit ascXdigit ∧ Law AscCtrl ascCtrl ∧ Law AscMeta ascMeta
theorem cursesAsciiClasses : CursesAsciiClasses := ⟨law ascCode_iff, law ascAlnum_iff, law ascAlpha_iff, law ascAscii_iff, law ascBlank_iff, law ascCntrl_iff, law ascDigit_iff, law ascGraph_iff, law ascLower_iff, law ascPrint_iff, law ascPunct_iff, law ascSpace_iff, law ascUpper_iff, law ascXdigit_iff, law ascCtrl_iff, law ascMeta_iff⟩
def CursesAsciiBits : Prop := Law (AscBits "&" 127) (ascBits "&" 127) ∧ Law (AscBits "&" 31) (ascBits "&" 31) ∧ Law (AscBits "|" 128) (ascBits "|" 128) ∧ Law AscUnctrl ascUnctrl
theorem cursesAsciiBits : CursesAsciiBits := ⟨law ascBits_iff, law ascBits_iff, law ascBits_iff, law ascUnctrl_iff⟩

def ascFrame : String := " What all entries of this file share: c may be a text, an int, a bool, a float, None, bytes, a container, or an object with operators of its own. C is _ctoi(c): for a text with one character its code, for another text a TypeError \"ord() expected a character, but string of length N found\", and for what is no text c itself. Each function that uses C has this TypeError first. A subclass of str counts as its text. `a <= C` and the like: numbers are compared by their value, a nan is in no range, and what is no number is a TypeError \"'<=' not supported between instances of 'int' and 'K'\", with the operator and the classes in the order of the comparison that is done first. `a <= C <= b` is False when a <= C is, and then C <= b is not done. `C == n` is False for what is no number. An object with operators of its own is asked for each comparison, each &, each | and the truth of each answer, in this order, and what a comparison gives is given on as it is, so that the answer need not be a bool then; its & and | give an int. An exception of it goes on. `x or y` is x when x is true, and else y, and `x and y` is x when x is not true. "
def ascTried : String := " Difftest: difftest/textlibs_cursesascii.py: the real function runs with characters, numbers at and beside each limit, other values, and objects that write down each operation and give something made at random. The model must make the same operations and give the same outcome."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def ascEntries : List Entry := [
  { id := "curses-ascii-classes", pyFile := "Lib/curses/ascii.py", pyFns := ["_ctoi", "isalnum", "isalpha", "isascii", "isblank", "iscntrl", "isdigit", "isgraph", "islower", "isprint", "ispunct", "isspace", "isupper", "isxdigit", "isctrl", "ismeta"]
    statement := "_ctoi(c): C. isascii(c): 0 <= C <= 127. isdigit(c): 48 <= C <= 57. isgraph(c): 33 <= C <= 126. islower(c): 97 <= C <= 122. isprint(c): 32 <= C <= 126. isupper(c): 65 <= C <= 90. isctrl(c): 0 <= C < 32, so that 127 is none. ismeta(c): C > 127. isalpha(c): isupper(c) or islower(c). isalnum(c): isalpha(c) or isdigit(c). iscntrl(c): 0 <= C <= 31 or C == 127. isxdigit(c): isdigit(c) or 65 <= C <= 70 or 97 <= C <= 102. ispunct(c): isgraph(c) and not isalnum(c). isblank(c): whether C is equal to 9 or 32. isspace(c): whether C is equal to 9, 10, 11, 12, 13 or 32; the last two have no TypeError for what is no number."
    source := "Lib/curses/ascii.py:48-69", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.CursesAsciiClasses, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.cursesAsciiClasses
    notes := "Asc/Model.lean. The bodies are one comparison or two each. Wrong functions refuted (Asc/WrongAsc1.lean, Asc/WrongAsc2.lean, Asc/WrongAsc3.lean): ascCode_wrong1 to 4, ascAlnum_wrong1 to 4, ascAlpha_wrong1 to 4, ascAscii_wrong1 to 4, ascBlank_wrong1 to 4, ascCntrl_wrong1 to 4, ascDigit_wrong1 to 3, ascGraph_wrong1 to 3, ascLower_wrong1 to 3, ascPrint_wrong1 to 4, ascPunct_wrong1 to 4, ascSpace_wrong1 to 4, ascUpper_wrong1 to 3, ascXdigit_wrong1 to 4, ascCtrl_wrong1 to 3, ascMeta_wrong1 to 4." ++ utFrame ++ whFrame ++ ascFrame ++ ascTried },
  { id := "curses-ascii-bits", pyFile := "Lib/curses/ascii.py", pyFns := ["ascii", "ctrl", "alt", "unctrl"]
    statement := "ascii(c): C & 0x7f. ctrl(c): C & 0x1f. alt(c): C | 0x80. For a text the answer is the character with this code, and else the number. What is no int is a TypeError \"unsupported operand type(s) for &: 'K' and 'int'\", or with |, for a float too. unctrl(c): '^?' when C == 0x7f; else, with B = C & 0x7f, the character with the code B when isprint(B), and else '^' and the character with the code (B | 0x20) + 0x20: so 0x01 is '^A', 0x00 is '^@' and 0x1b is '^['; and '!' in front of this when C & 0x80 is not 0. For 0xff, and each other C that is not 0x7f and has C & 0x7f == 0x7f, the character behind '^' is that with the code 0x9f."
    source := "Lib/curses/ascii.py:71-99", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.CursesAsciiBits, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.cursesAsciiBits
    notes := "Asc/Model.lean. ascBits has the operator and the number as parameters. Wrong functions refuted (Asc/WrongAsc3.lean, Asc/WrongAsc4.lean): ascBits_wrong1 to 10, ascUnctrl_wrong1 to 6." ++ utFrame ++ whFrame ++ ascFrame ++ ascTried },
  { id := "curses-ascii-unctrl-meta", pyFile := "Lib/curses/ascii.py", pyFns := ["unctrl"]
    statement := "For each int C with C & 0x80 not 0, unctrl(C) is '!' and then what unctrl(C & 0x7f) gives."
    source := "Doc/library/curses.ascii.rst:220-221, Lib/curses/ascii.py:89-99", status := .refuted, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.UnctrlMeta, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.unctrlMeta_refuted
    bug := some "textlibs-curses-ascii-unctrl-meta-delete"
    notes := "False for 0xff: unctrl(0x7f) is '^?', but unctrl(0xff) is '!^' and the character 0x9f, because C == 0x7f is asked before the bit 0x80 is taken away." }
]
end PyLean.TextLibs
