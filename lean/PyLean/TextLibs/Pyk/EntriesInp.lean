import PyLean.TextLibs.Pyk.WrongPyk
import PyLean.TextLibs.Cii.Entries
import PyLean.TextLibs.Pyk.WrongPyk1
import PyLean.TextLibs.Pyk.WrongPyk2
import PyLean.TextLibs.Pyk.WrongPyk3
import PyLean.TextLibs.Pyk.WrongPyk4
import PyLean.TextLibs.Pyk.WrongPyk5

/-! Lib/_pyrepl/input.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def PyreplInputAbstract : Prop := Law (fun p : V × V => PkAbsPush p.1 p.2) (fun p => pkAbsPush p.1 p.2) ∧ Law PkAbsGet pkAbsGet ∧ Law PkAbsEmpty pkAbsEmpty
theorem pyreplInputAbstract : PyreplInputAbstract := ⟨law pkAbsPush_iff, law pkAbsGet_iff, law pkAbsEmpty_iff⟩
def PyreplInputKeymap : Prop := Law (fun p : V × PkGiven => PkInit p.1 p.2) (fun p => pkInit p.1 p.2) ∧ Law (fun p : V × V => PkPush p.1 p.2) (fun p => pkPush p.1 p.2) ∧ Law PkGet pkGet ∧ Law PkEmpty pkEmpty
theorem pyreplInputKeymap : PyreplInputKeymap := ⟨law pkInit_iff, law pkPush_iff, law pkGet_iff, law pkEmpty_iff⟩

def pkInpFrame : String := " Limits: objects and functions of the outside are self, the other objects that are given, and the functions and classes that are named with their calls here. What a body reads of them, sets on them or calls on them is asked, in this order, with its arguments, and the answers may be anything and may be exceptions of any kind, unless a kind is named here. An exception of any step goes on, and what would come after it is not done, unless the entry says something else. An exception is known by its class names and its text. None. at the end of a sentence says what the function gives. "
def pkInpTried : String := " Difftest: difftest/textlibs_pyreplsmall.py: the real function runs with stand-ins for all these that write down each question and give or raise something made at random. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def pkInpEntries : List Entry := [
  { id := "pyrepl-input-abstract", pyFile := "Lib/_pyrepl/input.py", pyFns := ["InputTranslator.push", "InputTranslator.get", "InputTranslator.empty"]
    statement := "The bodies of the abstract methods are constant: InputTranslator.push(self, evt) gives None, InputTranslator.get(self) None and InputTranslator.empty(self) True, for all arguments. Nothing is asked of self or evt, and nothing is changed."
    source := "Lib/_pyrepl/input.py:49-60", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.PyreplInputAbstract, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.pyreplInputAbstract
    notes := "Pyk/Model.lean. Wrong functions refuted (Pyk/WrongPyk1.lean, Pyk/WrongPyk2.lean): pkAbsPush_wrong1 to 3, pkAbsGet_wrong1 to 3, pkAbsEmpty_wrong1 to 3." ++ utFrame ++ whFrame ++ pkInpFrame ++ pkInpTried },
  { id := "pyrepl-input-keymap", pyFile := "Lib/_pyrepl/input.py", pyFns := ["KeymapTranslator.__init__", "KeymapTranslator.push", "KeymapTranslator.get", "KeymapTranslator.empty"]
    statement := "KeymapTranslator.__init__(self, keymap, verbose=False, invalid_cls=None, character_cls=None): sets verbose, keymap, invalid_cls and character_cls on self. For each pair (keyspec, command) of keymap, in this order, the dict d gets the command under tuple(parse_keys(keyspec)); a later pair with the same keys takes the place of an earlier one. When self.verbose is true d is printed. What compile_keymap(d, ()) gives is self.k and then self.ck; self.results is a new deque and self.stack a new list. None. push(self, evt), with key = evt.data and d = self.k.get(key). When d is a dict, key is appended to self.stack (to that list itself, no new one) and self.k = d. When d is None: if self.stack is true, or len(key) > 1, or unicodedata.category(key) == 'C', then (self.invalid_cls, self.stack + [key]) is appended to self.results; else self.k[key] = self.character_cls, and (self.character_cls, [key]) is appended. When d is something else, (d, self.stack + [key]) is appended. In these last two cases self.stack is a new empty list afterwards and self.k = self.ck. With a true self.verbose 'pushed' and evt.data are printed first with end='', and then 'transition', 'invalid', or 'matched' and d. None. get(self): what self.results.popleft() gives when self.results is true, and else None. empty(self): True when self.results is false, and else False."
    source := "Lib/_pyrepl/input.py:63-115", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.PyreplInputKeymap, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.pyreplInputKeymap
    notes := "Pyk/Model.lean. parse_keys() and compile_keymap() are functions of the outside here; parse_keys() gives a list of texts, as its own law says. category() gives two letters for each character, so that its comparison with 'C' is never true in a real run; the law has it with each answer. Wrong functions refuted (Pyk/WrongPyk2.lean, Pyk/WrongPyk3.lean): pkInit_wrong1 to 9, pkPush_wrong1 to 12, pkGet_wrong1 to 4, pkEmpty_wrong1 to 3." ++ utFrame ++ whFrame ++ pkInpFrame ++ pkInpTried }
]
end PyLean.TextLibs
