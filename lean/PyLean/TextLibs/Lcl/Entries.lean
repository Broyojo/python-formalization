import PyLean.TextLibs.Lcl.WrongLcl
import PyLean.TextLibs.Cp.Entries
import PyLean.TextLibs.Lcl.WrongLcl1
import PyLean.TextLibs.Lcl.WrongLcl2

/-! Lib/_threading_local.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def ThreadingLocalImpl : Prop := Law LclInit lclInit ∧ Law LclGet lclGet ∧ Law LclCreate lclCreate ∧ Law LclLocalGone lclLocalGone ∧ Law LclThreadGone lclThreadGone
theorem threadingLocalImpl : ThreadingLocalImpl := ⟨law lclInit_iff, law lclGet_iff, law lclCreate_iff, law lclLocalGone_iff, law lclThreadGone_iff⟩
def ThreadingLocalPatch : Prop := (∀ f l, Law (fun o => LclWith o f l) (fun o => lclWith o f l)) ∧ Law LclRead lclRead ∧ Law LclWrite lclWrite ∧ Law LclDelete lclDelete
theorem threadingLocalPatch : ThreadingLocalPatch := ⟨fun _ _ => law lclWith_iff, law lclRead_iff, law lclWrite_iff, law lclDelete_iff⟩
def ThreadingLocalNew : Prop := Law LclNew lclNew
theorem threadingLocalNew : ThreadingLocalNew := law lclNew_iff

def lclFrame : String := " Limits that all entries of this file share: self, the impl object where local uses it, threads and their __dict__, self.dicts, current_thread(), id(), ref(), RLock(), _localimpl() where local.__new__() makes one, and the functions object.__new__(), object.__getattribute__(), object.__setattr__() and object.__delattr__() are objects and functions of the outside. What a body reads of them, sets on them or calls on them is asked, in this order, with its arguments, and the answers may be anything and may be exceptions of any kind. So these laws say what one call does, and not what several threads do at once, nor when a reference dies. An exception of any step goes on, and what would come after it is not done, unless the entry says otherwise. An exception is known by its class names and its text. `None.` at the end of a sentence says what the function gives. This is the Python version of threading.local; the one in C is another function. "
def lclTried : String := " Difftest: difftest/textlibs_localmod.py: the real function runs with stand-ins for all these that write down each question and give or raise something made at random. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def lclEntries : List Entry := [
  { id := "threading-local-impl", pyFile := "Lib/_threading_local.py", pyFns := ["_localimpl.__init__", "_localimpl.get_dict", "_localimpl.create_dict"]
    statement := "_localimpl.__init__(self): self.key = '_threading_local._localimpl.' and the digits of id(self); self.dicts = a new empty dict. None. get_dict(self): self.dicts[id(current_thread())][1]; the KeyError of a thread that is not there goes on. create_dict(self): localdict is a new empty dict; with thread = current_thread() and idt = id(thread), wrlocal = ref(self, local_deleted) and then wrthread = ref(thread, thread_deleted); thread.__dict__[self.key] = wrlocal, where self.key was read before the thread was asked for; self.dicts[idt] = (wrthread, localdict). The answer is localdict itself. The two functions that it makes: local_deleted(_), when wrthread() is not None, does del wrthread().__dict__[key], and thread_deleted(_), when wrlocal() is not None, does wrlocal().dicts.pop(idt), a KeyError when idt is not there; each asks its reference once, and both give None."
    source := "Lib/_threading_local.py:28-65", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.ThreadingLocalImpl, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.threadingLocalImpl
    notes := "Lcl/Model.lean. In the law of create_dict() the two functions stand for themselves by name in the calls of ref(); what they do is said by laws of their own, with the values that they hold as arguments. Wrong functions refuted (Lcl/WrongLcl1.lean): lclInit_wrong1 to 3, lclGet_wrong1 to 3, lclCreate_wrong1 to 4, lclLocalGone_wrong1 to 4, lclThreadGone_wrong1 to 4." ++ utFrame ++ whFrame ++ lclFrame ++ lclTried },
  { id := "threading-local-patch", pyFile := "Lib/_threading_local.py", pyFns := ["_patch", "local.__getattribute__", "local.__setattr__", "local.__delattr__"]
    statement := "`with _patch(self): return f(*l)` for any function f and arguments l: impl = object.__getattribute__(self, '_local__impl'); dct = impl.get_dict(); when this is a KeyError, dct = impl.create_dict(), (args, kw) = impl.localargs, and self.__init__(*args, **kw) is called, all while the KeyError is handled. An exception of __init__() goes on, and the new dict stays. Then, in `with impl.locallock`, object.__setattr__(self, '__dict__', dct), and f(*l) gives the answer; a StopIteration of a step of _patch() itself comes out as a RuntimeError 'generator raised StopIteration', and one of f goes on as it is. The lock is given back also when one of these is an exception, which then goes on. __init__() runs without the lock. local.__getattribute__(self, name) is this with object.__getattribute__(self, name), local.__setattr__(self, name, value) with object.__setattr__(self, name, value), and local.__delattr__(self, name) with object.__delattr__(self, name). For a name that is == '__dict__' the last two are an AttributeError \"NAME object attribute '__dict__' is read-only\" with the repr() of self.__class__.__name__, and nothing else is asked."
    source := "Lib/_threading_local.py:68-79, 99-117", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.ThreadingLocalPatch, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.threadingLocalPatch
    notes := "Lcl/Model.lean. impl.localargs is a tuple of a tuple and a dict with str keys, as local.__new__() sets it; for another value the law says NOT THE SHAPE. A lock whose end swallows an exception, which an RLock does not do, makes the answer None for an exception of f, and a RuntimeError \"generator didn't yield\" for one of object.__setattr__(). A class whose __name__ is a tuple is not covered. Wrong functions refuted (Lcl/WrongLcl1.lean, Lcl/WrongLcl2.lean): lclWith_wrong1 to 9, lclRead_wrong1 to 3, lclWrite_wrong1 to 5, lclDelete_wrong1 to 3." ++ utFrame ++ whFrame ++ lclFrame ++ lclTried },
  { id := "threading-local-new", pyFile := "Lib/_threading_local.py", pyFns := ["local.__new__"]
    statement := "local.__new__(cls, /, *args, **kw): when there are args or kw and cls.__init__ is object.__init__, a TypeError 'Initialization arguments are not supported'; cls.__init__ is read only when there are some. Else self = object.__new__(cls), impl = _localimpl(), impl.localargs = (args, kw), impl.locallock = RLock(), object.__setattr__(self, '_local__impl', impl), and impl.create_dict(), whose answer is not used. The answer is self. __init__() is not called here."
    source := "Lib/_threading_local.py:85-97", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.ThreadingLocalNew, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.threadingLocalNew
    notes := "Lcl/Model.lean. Wrong functions refuted (Lcl/WrongLcl1.lean, Lcl/WrongLcl2.lean): lclNew_wrong1 to 6." ++ utFrame ++ whFrame ++ lclFrame ++ lclTried }
]
end PyLean.TextLibs
