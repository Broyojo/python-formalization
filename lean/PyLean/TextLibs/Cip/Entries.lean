import PyLean.TextLibs.Cip.WrongCip
import PyLean.TextLibs.Scm.Entries
import PyLean.TextLibs.Cip.WrongCip1
import PyLean.TextLibs.Cip.WrongCip2

/-! Lib/concurrent/interpreters/_crossinterp.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def CrossinterpClassonly : Prop := (∀ o, Law (CipInit o) (cipInit o)) ∧ (∀ n, Law (fun a => CipName a n) (fun a => cipName a n)) ∧ (∀ c, Law (fun a => CipGet a c) (fun a => cipGet a c))
theorem crossinterpClassonly : CrossinterpClassonly := ⟨fun _ => law cipInit_iff, fun _ => law cipName_iff, fun _ => law cipGet_iff⟩
def CrossinterpItem : Prop := (∀ ty k m n, Law (fun a => CipMake ty a k m n) (fun a => cipMake ty a k m n)) ∧ Law CipNew cipNew ∧ Law CipShow cipShow
theorem crossinterpItem : CrossinterpItem := ⟨fun _ _ _ _ => law cipMake_iff, law cipNew_iff, law cipShow_iff⟩
def CrossinterpFlags : Prop := Law CipFlag cipFlag ∧ (∀ x, Law (fun a => CipBack a x) (fun a => cipBack a x))
theorem crossinterpFlags : CrossinterpFlags := ⟨law cipFlag_iff, fun _ => law cipBack_iff⟩

def cipFrame : String := " Limits that all entries of this file share: self, the classes, classmethod(), type(), object.__new__() and the class of the exception that is raised are objects and functions of the outside. What a body reads of them, sets on them or calls on them is asked, in this order, with its arguments, and the answers may be anything and may be exceptions of any kind. An exception of any step goes on, and what would come after it is not done. An exception is known by its class names and its text. UNBOUND, UNBOUND_ERROR and UNBOUND_REMOVE are known by their names; each of them is one object. `None.` at the end of a sentence says what the function gives. "
def cipTried : String := " Difftest: difftest/textlibs_crossitem.py: the real function runs with stand-ins for all these that write down each question and give or raise something made at random. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def cipEntries : List Entry := [
  { id := "crossinterp-classonly", pyFile := "Lib/concurrent/interpreters/_crossinterp.py", pyFns := ["classonly.__init__", "classonly.__set_name__", "classonly.__get__"]
    statement := "classonly(value): self.value = value, self.getter = classmethod(value).__get__, self.name = None. None. __set_name__(self, cls, name): self.name = name when self.name is None, and else a TypeError 'already used', so a second name in a class body is an error, also the same one; cls is not looked at. None. __get__(self, obj, cls): self.getter(None, cls) when obj is None, as for the class itself, and that is the function bound to cls. For any other obj, also a false one, an AttributeError whose text is self.name."
    source := "Lib/concurrent/interpreters/_crossinterp.py:15-29", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.CrossinterpClassonly, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.crossinterpClassonly
    notes := "Cip/Model.lean. A name that is neither a str nor None is NOT THE SHAPE in the AttributeError. Wrong functions refuted (Cip/WrongCip1.lean): cipInit_wrong1 to 4, cipName_wrong1 to 3, cipGet_wrong1 to 4." ++ utFrame ++ whFrame ++ cipFrame ++ cipTried },
  { id := "crossinterp-item", pyFile := "Lib/concurrent/interpreters/_crossinterp.py", pyFns := ["UnboundItem.singleton", "UnboundItem.__new__", "UnboundItem.__repr__"]
    statement := "UnboundItem.singleton(kind, module, name='UNBOUND') of a class cls: a new class type('UnboundKItem', (cls,), d), where K is kind.capitalize() and d has _MODULE = module, _NAME = name and __doc__ = doc; the answer is object.__new__() of it, a new object each time. doc is cls.__doc__, in which, unless it is empty or None, kind stands first for each 'cross-interpreter container' and then for each 'cross-interpreter'. With such a doc, a kind that is no str is a TypeError 'replace() argument 2 must be str, not KIND', where KIND is None or the name of the type of kind, cut after 50 bytes of UTF-8. Without one, as for a subclass whose __doc__ is None or '' and for the class itself under python3 -OO, only capitalize() is asked of kind: b'q' gives a class \"Unboundb'Q'Item\", and None an AttributeError \"'NoneType' object has no attribute 'capitalize'\". UnboundItem.__new__(cls): always an Exception 'use M.N', where M is cls._MODULE and N is cls._NAME. UnboundItem.__repr__(self): 'M.N' with self._MODULE and self._NAME."
    source := "Lib/concurrent/interpreters/_crossinterp.py:41-68", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.CrossinterpItem, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.crossinterpItem
    notes := "Cip/Model.lean. ty gives the name of the type of a value for the text of the TypeError. Wrong functions refuted (Cip/WrongCip1.lean): cipMake_wrong1 to 7, cipNew_wrong1 to 3, cipShow_wrong1 to 3." ++ utFrame ++ whFrame ++ cipFrame ++ cipTried },
  { id := "crossinterp-flags", pyFile := "Lib/concurrent/interpreters/_crossinterp.py", pyFns := ["serialize_unbound", "resolve_unbound"]
    statement := "serialize_unbound(unbound): the tuple (1,) for UNBOUND_REMOVE, (2,) for UNBOUND_ERROR and (3,) for UNBOUND. resolve_unbound(flag, exctype_destroyed): UNBOUND itself for 3; for 2 exctype_destroyed(\"item's original interpreter destroyed\") is raised; for 1 a NotImplementedError without a text. So the way back is there for UNBOUND alone. A flag counts by its value, so 3.0 is 3 and True is 1. For anything else each of the two is a NotImplementedError 'unsupported unbound replacement op R', where R is the repr() of it, with the KeyError as its context; an unhashable one, such as a list, a dict or a set, is the TypeError \"cannot use 'list' as a dict key (unhashable type: 'list')\"."
    source := "Lib/concurrent/interpreters/_crossinterp.py:72-107", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.CrossinterpFlags, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.crossinterpFlags
    notes := "Cip/Model.lean. An object is hashed by its identity. The repr() of UNBOUND_ERROR and UNBOUND_REMOVE, which have an address in it, is NOT THE SHAPE. concurrent.interpreters._queues.UNBOUND, which singleton() has made, is another object than UNBOUND, and so it is refused by serialize_unbound(). The last `else` of resolve_unbound() (:106-107) is never reached, as the dict holds these three. When exctype_destroyed() gives no exception it is the TypeError 'exceptions must derive from BaseException'. Wrong functions refuted (Cip/WrongCip1.lean, Cip/WrongCip2.lean): cipFlag_wrong1 to 5, cipBack_wrong1 to 4." ++ utFrame ++ whFrame ++ cipFrame ++ cipTried }
]
end PyLean.TextLibs
