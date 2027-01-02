import PyLean.TextLibs.Pyk.WrongPyk
import PyLean.TextLibs.Cii.Entries
import PyLean.TextLibs.Pyk.WrongPyk1
import PyLean.TextLibs.Pyk.WrongPyk2
import PyLean.TextLibs.Pyk.WrongPyk3
import PyLean.TextLibs.Pyk.WrongPyk4
import PyLean.TextLibs.Pyk.WrongPyk5

/-! Lib/_pyrepl/trace.py: the entry -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def PyreplTrace : Prop := Law PkTrace pkTrace ∧ Law (fun p : V × Option V => PkShort p.1 p.2) (fun p => pkShort p.1 p.2)
theorem pyreplTrace : PyreplTrace := ⟨law pkTrace_iff, law pkShort_iff⟩

def pkTrcFrame : String := " Limits: objects and functions of the outside are self, the other objects that are given, and the functions and classes that are named with their calls here. What a body reads of them, sets on them or calls on them is asked, in this order, with its arguments, and the answers may be anything and may be exceptions of any kind, unless a kind is named here. An exception of any step goes on, and what would come after it is not done, unless the entry says something else. An exception is known by its class names and its text. None. at the end of a sentence says what the function gives. "
def pkTrcTried : String := " Difftest: difftest/textlibs_pyreplsmall.py: the real function runs with stand-ins for all these that write down each question and give or raise something made at random. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def pkTrcEntries : List Entry := [
  { id := "pyrepl-trace", pyFile := "Lib/_pyrepl/trace.py", pyFns := ["trace", "trace_text"]
    statement := "trace(line, *k, **kw), the one that is defined when sys.platform is not 'emscripten': nothing when trace_file is None, and then line is not looked at. Else line becomes line.format(*k, **kw) when there is an argument in k or kw, and stays as it is without one, so that braces in it do no harm; a line that is no text and no object of the outside, such as None or 5, is the AttributeError of format() when there is an argument. Then trace_file.write(line + '\\n') and trace_file.flush(). None. trace_text(text, limit=60): repr(text[:limit] + '...') when len(text) > limit, and else repr(text). A limit below 0 leaves out as many characters at the end. Something without a length is a TypeError, and so is a bytes, a list or a tuple that is longer than limit, as '...' cannot be added to it; a shorter one is shown with its repr(). A limit that is no number is the TypeError of the comparison, and a float one that of the cut when the text is longer."
    source := "Lib/_pyrepl/trace.py:28-40", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.PyreplTrace, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.pyreplTrace
    notes := "Pyk/Model.lean. trace_file is that of the module, which opens it when the environment names one; the law takes it as an argument. What str.format() makes of a text is asked of the outside. An object of the outside as limit is not covered. Wrong functions refuted (Pyk/WrongPyk3.lean): pkTrace_wrong1 to 6, pkShort_wrong1 to 7." ++ utFrame ++ whFrame ++ pkTrcFrame ++ pkTrcTried }
]
end PyLean.TextLibs
