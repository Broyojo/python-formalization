import PyLean.TextLibs.Sbi.WrongSbi
import PyLean.TextLibs.Cp.Entries
import PyLean.TextLibs.Sbi.WrongSbi1
import PyLean.TextLibs.Sbi.WrongSbi2

/-! Lib/_sitebuiltins.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def SitebuiltinsQuitter : Prop := Law SbiMake sbiMake ∧ Law SbiRepr sbiRepr ∧ Law SbiExit sbiExit
theorem sitebuiltinsQuitter : SitebuiltinsQuitter := ⟨law sbiMake_iff, law sbiRepr_iff, law sbiExit_iff⟩
def SitebuiltinsPrinter : Prop := Law SbiPrinter sbiPrinter ∧ Law SbiSetup sbiSetup ∧ Law SbiShow sbiShow ∧ Law SbiCall sbiCall
theorem sitebuiltinsPrinter : SitebuiltinsPrinter := ⟨law sbiPrinter_iff, law sbiSetup_iff, law sbiShow_iff, law sbiCall_iff⟩
def SitebuiltinsHelper : Prop := Law SbiHelper sbiHelper ∧ Law SbiHelp sbiHelp
theorem sitebuiltinsHelper : SitebuiltinsHelper := ⟨law sbiHelper_iff, law sbiHelp_iff⟩

def sbiFrame : String := " Limits that all entries of this file share: self, sys.stdin, files, open(), os.path.join(), import statements, print(), pydoc.help() and the pager are objects and functions of the outside. self.__name and the like are the attributes _Printer__name and so on. What a body reads of them, sets on them or calls on them is asked, in this order, with its arguments, and the answers may be anything and may be exceptions of any kind. An exception of any step goes on, and what would come after it is not done, unless the entry says otherwise. An exception is known by its class names and its text. Where a parameter is left out, the law has the default. `None.` at the end of a sentence says what the function gives. "
def sbiTried : String := " Difftest: difftest/textlibs_sitecodehash.py: the real function runs with stand-ins for all these that write down each question and give or raise something made at random. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def sbiEntries : List Entry := [
  { id := "sitebuiltins-quitter", pyFile := "Lib/_sitebuiltins.py", pyFns := ["Quitter.__init__", "Quitter.__repr__", "Quitter.__call__"]
    statement := "Quitter.__init__(self, name, eof): self.name = name, and then self.eof = eof. None. Quitter.__repr__(self): 'Use NAME() or EOF to exit' with str() of self.name and of self.eof. Quitter.__call__(self, code=None): sys.stdin.close() is called, and an exception of any kind that reading sys.stdin or this call raises is dropped, a KeyboardInterrupt too; then SystemExit(code) is raised, so there is never an answer. self is not looked at."
    source := "Lib/_sitebuiltins.py:13-26", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.SitebuiltinsQuitter, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.sitebuiltinsQuitter
    notes := "Sbi/Model.lean. Wrong functions refuted (Sbi/WrongSbi1.lean): sbiMake_wrong1 to 3, sbiRepr_wrong1 to 3, sbiExit_wrong1 to 4." ++ utFrame ++ whFrame ++ sbiFrame ++ sbiTried },
  { id := "sitebuiltins-printer", pyFile := "Lib/_sitebuiltins.py", pyFns := ["_Printer.__init__", "_Printer.__setup", "_Printer.__repr__", "_Printer.__call__"]
    statement := "_Printer.__init__(self, name, data, files=(), dirs=()): self.__name = name, self.__data = data, self.__lines = a new empty list, and self.__filenames = the new list of os.path.join(dir, filename) for each dir of dirs and in it each filename of files; so it is empty when one of the two is left out. files is gone through once for each dir. None. __setup(self): nothing when self.__lines is true. Else the names of self.__filenames are tried in order: open(filename, encoding='utf-8') in a with statement, and its read() gives data; the first one without an OSError ends the search, also when the file is empty. An OSError of open(), read() or of closing the file leads to the next name, and data of a file that was read but not closed without error stays. An exception of another kind, such as a UnicodeDecodeError, goes on. When data is not true, it is self.__data. Then self.__lines = data.split('\\n'), a new list, and self.__linecnt = its length. None. __repr__(self): self.__setup(), and then '\\n'.join(self.__lines) when there are not more than self.MAXLINES lines, and else 'Type NAME() to see the full NAME text', with str(self.__name) made twice. __call__(self): get_pager is that of _pyrepl.pager; when this import is a ModuleNotFoundError, that of pydoc; and when this is one too, a function whose pager is print() of the text without the title. Another ImportError goes on. Then self.__setup(), pager = get_pager(), and pager('\\n'.join(self.__lines), title=self.__name). None."
    source := "Lib/_sitebuiltins.py:29-83", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.SitebuiltinsPrinter, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.sitebuiltinsPrinter
    notes := "Sbi/Model.lean. self.__filenames is a list or a tuple in the law. A file whose end swallows an exception of read() leaves data as it was and ends the search. A member of __lines that is no str is the TypeError of join(). MAXLINES is an int. Wrong functions refuted (Sbi/WrongSbi1.lean, Sbi/WrongSbi2.lean): sbiPrinter_wrong1 to 5, sbiSetup_wrong1 to 6, sbiShow_wrong1 to 4, sbiCall_wrong1 to 5." ++ utFrame ++ whFrame ++ sbiFrame ++ sbiTried },
  { id := "sitebuiltins-helper", pyFile := "Lib/_sitebuiltins.py", pyFns := ["_Helper.__repr__", "_Helper.__call__"]
    statement := "_Helper.__repr__(self): 'Type help() for interactive help, or help(object) for help about object.'; this body is constant, and self is not looked at. _Helper.__call__(self, *args, **kwds): pydoc is imported, and pydoc.help(*args, **kwds) gives the answer, as it is."
    source := "Lib/_sitebuiltins.py:96-101", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.SitebuiltinsHelper, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.sitebuiltinsHelper
    notes := "Sbi/Model.lean. Wrong functions refuted (Sbi/WrongSbi2.lean): sbiHelper_wrong1 to 3, sbiHelp_wrong1 to 4." ++ utFrame ++ whFrame ++ sbiFrame ++ sbiTried }
]
end PyLean.TextLibs
