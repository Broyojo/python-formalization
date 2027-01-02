import PyLean.TextLibs.Pyk.WrongPyk
import PyLean.TextLibs.Cii.Entries
import PyLean.TextLibs.Pyk.WrongPyk1
import PyLean.TextLibs.Pyk.WrongPyk2
import PyLean.TextLibs.Pyk.WrongPyk3
import PyLean.TextLibs.Pyk.WrongPyk4
import PyLean.TextLibs.Pyk.WrongPyk5

/-! Lib/_pyrepl/content.py: the entry -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def PyreplContent : Prop := Law PkOnLine pkOnLine ∧ Law PkPrompt pkPrompt ∧ Law PkFragments pkFragments
theorem pyreplContent : PyreplContent := ⟨law pkOnLine_iff, law pkPrompt_iff, law pkFragments_iff⟩

def pkCntFrame : String := " Limits: objects and functions of the outside are self, the other objects that are given, and the functions and classes that are named with their calls here. What a body reads of them, sets on them or calls on them is asked, in this order, with its arguments, and the answers may be anything and may be exceptions of any kind, unless a kind is named here. An exception of any step goes on, and what would come after it is not done, unless the entry says something else. An exception is known by its class names and its text. None. at the end of a sentence says what the function gives. "
def pkCntTried : String := " Difftest: difftest/textlibs_pyreplsmall.py: the real function runs with stand-ins for all these that write down each question and give or raise something made at random. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def pkCntEntries : List Entry := [
  { id := "pyrepl-content", pyFile := "Lib/_pyrepl/content.py", pyFns := ["SourceLine.cursor_on_line", "process_prompt", "build_body_fragments"]
    statement := "cursor_on_line: True when self.cursor_index is not None, and else False; so the place 0 is True. process_prompt(prompt) for a text: the prompt is taken once without the characters \\x01 and \\x02, which is the text, and once without the parts between them too, which is what is seen (see pyrepl-widths for unbracket()). For each line of the text that ends with a newline, ContentFragment(line, wlen(line as it is seen)) is made, in this order. Then PromptContent(a tuple of these, the rest of the text, wlen(the rest as it is seen)) is given. build_body_fragments(buffer, colors, start_index): a tuple with one ContentFragment(text, width, style) for each character that iter_display_chars(buffer, colors, start_index) gives. For colors None each style is StyleRef(), and THEME() is not asked. Else theme = THEME() is asked once, before the characters, also for an empty list of colors, and the style is StyleRef.from_tag(tag, theme[tag]) for a character with a true tag, and else StyleRef(). A StopIteration that one of these raises for a character becomes the RuntimeError 'generator raised StopIteration'."
    source := "Lib/_pyrepl/content.py:73-136", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.PyreplContent, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.pyreplContent
    notes := "Pyk/Model.lean. wlen(), iter_display_chars(), THEME() and the classes are of the outside here; iter_display_chars() gives its characters as a list, so what happens between two of them is not in the law, and THEME() gives an object whose [] is asked (a ThemeSection in a real run). The cause of the RuntimeError is not in the law. Wrong functions refuted (Pyk/WrongPyk5.lean): pkOnLine_wrong1 to 3, pkPrompt_wrong1 to 6, pkFragments_wrong1 to 8." ++ utFrame ++ whFrame ++ pkCntFrame ++ pkCntTried }
]
end PyLean.TextLibs
