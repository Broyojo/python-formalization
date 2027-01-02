import PyLean.TextLibs.Cpr.WrongCpr
import PyLean.TextLibs.Cp.Entries
import PyLean.TextLibs.Cpr.WrongCpr1
import PyLean.TextLibs.Cpr.WrongCpr2
import PyLean.TextLibs.Cpr.WrongCpr3

/-! Lib/copyreg.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def CopyregRegister : Prop := Law CprPickle cprPickle ∧ Law CprCons cprCons
theorem copyregRegister : CopyregRegister := ⟨law cprPickle_iff, law cprCons_iff⟩
def CopyregReducers : Prop := Law CprComplex cprComplex ∧ Law CprUnion cprUnion ∧ Law CprSuper cprSuper
theorem copyregReducers : CopyregReducers := ⟨law cprComplex_iff, law cprUnion_iff, law cprSuper_iff⟩
def CopyregReduce : Prop := Law CprRebuild cprRebuild ∧ Law CprReduce cprReduce
theorem copyregReduce : CopyregReduce := ⟨law cprRebuild_iff, law cprReduce_iff⟩
def CopyregNewobj : Prop := Law (fun a : V × List V => CprNew a.1 a.2) (fun a => cprNew a.1 a.2) ∧ Law (fun a : V × V × V => CprNewEx a.1 a.2.1 a.2.2) (fun a => cprNewEx a.1 a.2.1 a.2.2)
theorem copyregNewobj : CopyregNewobj := ⟨law cprNew_iff, law cprNewEx_iff⟩
def CopyregSlotnames : Prop := Law CprSlotNames cprSlotNames
theorem copyregSlotnames : CopyregSlotnames := law cprSlotNames_iff
def CopyregExtensions : Prop := Law CprAdd cprAdd ∧ Law CprRemove cprRemove ∧ Law CprClear cprClear
theorem copyregExtensions : CopyregExtensions := ⟨law cprAdd_iff, law cprRemove_iff, law cprClear_iff⟩

def cprFrame : String := " Limits that all entries of this file share: objects, classes, and the dicts dispatch_table, _extension_registry, _inverted_registry and _extension_cache of the module are objects of the outside. What a body reads of them, calls on them, looks up, sets or deletes in them is asked, in this order, and the answers may be anything and may be exceptions of any kind. So these laws say what is done with the tables, and not that a table gives back what was put into it. callable(), type(), isinstance(new, type(int.__new__)) and int() of what is no int are asked too. An exception of any step goes on, and what would come after it is not done, unless the entry says otherwise: a table that was written stays so. An exception is known by its class names and its text; what its __cause__ and __context__ are, and that one is raised `from None`, is said in words and is not in the laws. `x is y` is that of the objects. Scope: an AssertionError is that of Python without -O. cls.__flags__ is an int, and cls.__name__ and the names in __slots__ are texts, as Python has it for a class. module and name are no objects with an == of their own, and a code is no nan and no infinity; numbers are equal by their value, so that True and 1.0 stand for the code 1. An object whose attribute is not there is one that gives an AttributeError. `None.` at the end of a sentence says what the function gives. "
def cprTried : String := " Difftest: difftest/textlibs_copyregmod.py: the real function runs with classes, objects and tables as stand-ins that write down each question and give or raise something made at random. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def cprEntries : List Entry := [
  { id := "copyreg-register", pyFile := "Lib/copyreg.py", pyFns := ["pickle", "constructor"]
    statement := "constructor(object): a TypeError \"constructors must be callable\" when callable(object) is not true. None. pickle(ob_type, pickle_function, constructor_ob=None): a TypeError \"reduction functions must be callable\" when callable(pickle_function) is not true, and the table is not written; else dispatch_table[ob_type] = pickle_function, and after that, when constructor_ob is not None, what constructor(constructor_ob) does: the function stays in the table when this raises. None."
    source := "Lib/copyreg.py:12-24", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.CopyregRegister, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.copyregRegister
    notes := "Cpr/Model.lean. Wrong functions refuted (Cpr/WrongCpr1.lean): cprPickle_wrong1 to 4, cprCons_wrong1 to 3." ++ utFrame ++ whFrame ++ cprFrame ++ cprTried },
  { id := "copyreg-reducers", pyFile := "Lib/copyreg.py", pyFns := ["pickle_complex", "pickle_union", "pickle_super"]
    statement := "pickle_complex(c): the tuple (complex, (c.real, c.imag)). pickle_union(obj): (operator.getitem, (typing.Union, obj.__args__)). pickle_super(obj): (super, (obj.__thisclass__, obj.__self__)). The attributes are read in this order, and nothing else is asked."
    source := "Lib/copyreg.py:28-40", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.CopyregReducers, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.copyregReducers
    notes := "Cpr/Model.lean. Wrong functions refuted (Cpr/WrongCpr1.lean): cprComplex_wrong1 to 3, cprUnion_wrong1 to 3, cprSuper_wrong1 to 3." ++ utFrame ++ whFrame ++ cprFrame ++ cprTried },
  { id := "copyreg-reduce", pyFile := "Lib/copyreg.py", pyFns := ["_reconstructor", "_reduce_ex"]
    statement := "_reconstructor(cls, base, state): when base is the class object, object.__new__(cls). Else obj = base.__new__(cls, state), and, when base.__init__ != object.__init__, base.__init__(obj, state), whose answer is not looked at; the answer is obj. _reduce_ex(self, proto): an AssertionError without a text when proto < 2 is not true. Else, with cls = self.__class__, base is the first class of cls.__mro__ that has a __flags__ without the bit 1 << 9, or whose __new__ is of the type of int.__new__ and has this class as its __self__; the class object when there is none. When base is object, state is None; when it is cls, a TypeError \"cannot pickle 'NAME' object\", where 'NAME' is repr(cls.__name__); else state = base(self). dict is self.__getstate__(); but when type(self).__getstate__ is object.__getstate__ and self has a __slots__ that is true, a TypeError \"a class that defines __slots__ without defining __getstate__ cannot be pickled\". When reading self.__getstate__ is an AttributeError: for a self with a __slots__ that is true a TypeError \"cannot pickle 'NAME' object: a class that defines __slots__ without defining __getstate__ cannot be pickled with protocol PROTO\", raised from None, and else dict is self.__dict__, or None when that is an AttributeError. The answer is (_reconstructor, (cls, base, state), dict) when dict is true, and else (_reconstructor, (cls, base, state))."
    source := "Lib/copyreg.py:46-99", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.CopyregReduce, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.copyregReduce
    notes := "Cpr/Model.lean. Wrong functions refuted (Cpr/WrongCpr1.lean, Cpr/WrongCpr2.lean): cprRebuild_wrong1 to 5, cprReduce_wrong1 to 5." ++ utFrame ++ whFrame ++ cprFrame ++ cprTried },
  { id := "copyreg-newobj", pyFile := "Lib/copyreg.py", pyFns := ["__newobj__", "__newobj_ex__"]
    statement := "__newobj__(cls, *args): cls.__new__(cls, *args). __newobj_ex__(cls, args, kwargs): cls.__new__(cls, *args, **kwargs), where first cls.__new__ is read, then args is gone through as by list(args), and then kwargs is looked at: a TypeError \"Value after * must be an iterable, not NAME\" for an args that is none, \"Value after ** must be a mapping, not NAME\" for a kwargs that is none, and \"keywords must be strings\" for a key that is no text. The answer is that of the call, as it is."
    source := "Lib/copyreg.py:103-110", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.CopyregNewobj, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.copyregNewobj
    notes := "Cpr/Model.lean. kwargs is a dict, or no mapping. Wrong functions refuted (Cpr/WrongCpr2.lean): cprNew_wrong1 to 3, cprNewEx_wrong1 to 3." ++ utFrame ++ whFrame ++ cprFrame ++ cprTried },
  { id := "copyreg-slotnames", pyFile := "Lib/copyreg.py", pyFns := ["_slotnames"]
    statement := "_slotnames(cls): cls.__dict__.get('__slotnames__'), as it is, when it is not None. Else a new list: empty when cls has no __slots__, and else with the names of the slots of each class c of cls.__mro__ that has '__slots__' in c.__dict__, in this order. The slots of c are the members of c.__dict__['__slots__'], or this itself when it is a text. '__dict__' and '__weakref__' are left out. A name that begins with '__' and does not end with '__' gets '_' and c.__name__ without the '_' at its beginning in front, unless nothing is left of c.__name__ then; c.__name__ is read for each of these names. Each other name stays as it is. Then cls.__slotnames__ = this list, and an exception of this, of any kind, is no matter. The answer is this list, the object itself."
    source := "Lib/copyreg.py:112-161", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.CopyregSlotnames, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.copyregSlotnames
    notes := "Cpr/Model.lean. Wrong functions refuted (Cpr/WrongCpr2.lean): cprSlotNames_wrong1 to 5." ++ utFrame ++ whFrame ++ cprFrame ++ cprTried },
  { id := "copyreg-extensions", pyFile := "Lib/copyreg.py", pyFns := ["add_extension", "remove_extension", "clear_extension_cache"]
    statement := "add_extension(module, name, code): code = int(code); a ValueError \"code out of range\" unless 1 <= code <= 0x7fffffff. With key = (module, name), nothing is done when _extension_registry.get(key) == code and _inverted_registry.get(code) == key. Else, when key is in _extension_registry, a ValueError \"key KEY is already registered with code CODE\", where KEY is str(key) and CODE is str(_extension_registry[key]); and when code is in _inverted_registry, a ValueError \"code CODE is already in use for key KEY\", where CODE is str(code) and KEY is str(_inverted_registry[code]). Else _extension_registry[key] = code and then _inverted_registry[code] = key. None. remove_extension(module, name, code): when _extension_registry.get(key) != code or _inverted_registry.get(code) != key, a ValueError \"key KEY is not registered with code CODE\", with str(key) and str(code), and nothing is removed; the second is not asked when the first is true. Else del _extension_registry[key], del _inverted_registry[code], and del _extension_cache[code] when code is in it. code is used as it is, without int(). None. clear_extension_cache(): _extension_cache.clear(). None."
    source := "Lib/copyreg.py:178-209", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.CopyregExtensions, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.copyregExtensions
    notes := "Cpr/Model.lean. Wrong functions refuted (Cpr/WrongCpr2.lean, Cpr/WrongCpr3.lean): cprAdd_wrong1 to 4, cprRemove_wrong1 to 4, cprClear_wrong1 to 4." ++ utFrame ++ whFrame ++ cprFrame ++ cprTried }
]
end PyLean.TextLibs
