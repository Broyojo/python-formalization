import PyLean.TextLibs.Sgn.WrongSgn
import PyLean.TextLibs.Cp.Entries
import PyLean.TextLibs.Sgn.WrongSgn1
import PyLean.TextLibs.Sgn.WrongSgn2

/-! Lib/signal.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def SignalEnums : Prop := Law (fun a : V × V => SgnEnum a.1 a.2) (fun a => sgnEnum a.1 a.2) ∧ Law SgnInt sgnInt ∧ Law (fun a : V × V => SgnWraps a.1 a.2) (fun a => sgnWraps a.1 a.2)
theorem signalEnums : SignalEnums := ⟨law sgnEnum_iff, law sgnInt_iff, law sgnWraps_iff⟩
def SignalHandlers : Prop := Law (fun a : V × V => SgnSignal a.1 a.2) (fun a => sgnSignal a.1 a.2) ∧ Law SgnGet sgnGet ∧ Law SgnWait sgnWait
theorem signalHandlers : SignalHandlers := ⟨law sgnSignal_iff, law sgnGet_iff, law sgnWait_iff⟩
def SignalSets : Prop := Law (fun a : V × V => SgnMask a.1 a.2) (fun a => sgnMask a.1 a.2) ∧ Law SgnPending sgnPending ∧ Law SgnValid sgnValid
theorem signalSets : SignalSets := ⟨law sgnMask_iff, law sgnPending_iff, law sgnValid_iff⟩

def sgnFrame : String := " Limits that all entries of this file share: the functions of the C module _signal, and a class of enum members that is called with a number, are calls of the outside with their arguments, whose answers may be anything and which may raise anything. So these laws say how arguments and answers are changed, and not what a signal does. int(x) of an int or a bool is known, and of every other value it is asked, and so is isinstance(x, int) of an object; a number, a text, None and a container are an int when they are an int or a bool. The members of a set are numbers, texts, None, tuples of these, or objects that are equal only to themselves: what _signal gives for a set has numbers in it, and the members of Signals for different numbers are not equal. A set is written as the list of its members in the order in which they were put into it. An exception of any step goes on, and what would come after it is not done, unless the entry says otherwise. An exception is known by its class names and its text. pthread_sigmask(), sigpending(), sigwait() and valid_signals() of the module exist only where _signal has a function of this name (sigwait() is there for 'sigwait', and so on), and the decorator lines give signal(), getsignal() and these four the __doc__ of the function of _signal with the same name: the entries speak of the bodies. "
def sgnTried : String := " Difftest: difftest/textlibs_signalmod.py: the real function runs with stand-ins for _signal, Signals, Handlers and int(), which write down each call and give or raise something made at random: no handler is set. The model gets the same answers and must make the same calls and give the same outcome."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def sgnEntries : List Entry := [
  { id := "signal-enums", pyFile := "Lib/signal.py", pyFns := ["_int_to_enum", "_enum_to_int", "_wraps"]
    statement := "_int_to_enum(value, enum_klass): value itself when it is no int, and then the class is not called. Else enum_klass(value), and value itself when this is a ValueError. _enum_to_int(value): int(value), and value itself when this is a ValueError or a TypeError; True gives 1. _wraps(wrapped) gives a function of wrapper: wrapper.__doc__ = wrapped.__doc__, and the answer is wrapper, the object itself; wrapped.__doc__ is read when this function is called."
    source := "Lib/signal.py:24-54", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.SignalEnums, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.signalEnums
    notes := "Sgn/Model.lean. Wrong functions refuted (Sgn/WrongSgn1.lean): sgnEnum_wrong1 to 5, sgnInt_wrong1 to 5, sgnWraps_wrong1 to 4." ++ utFrame ++ whFrame ++ sgnFrame ++ sgnTried },
  { id := "signal-handlers", pyFile := "Lib/signal.py", pyFns := ["signal", "getsignal", "sigwait"]
    statement := "E(x, K) is _int_to_enum(x, K) and I(x) is _enum_to_int(x), as in signal-enums. signal(signalnum, handler): E(_signal.signal(I(signalnum), I(handler)), Handlers), where I(signalnum) comes first. getsignal(signalnum): E(_signal.getsignal(signalnum), Handlers), where signalnum is given as it is. sigwait(sigset): E(_signal.sigwait(sigset), Signals)."
    source := "Lib/signal.py:57-65 and 83-85", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.SignalHandlers, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.signalHandlers
    notes := "Sgn/Model.lean. Wrong functions refuted (Sgn/WrongSgn1.lean, Sgn/WrongSgn2.lean): sgnSignal_wrong1 to 5, sgnGet_wrong1 to 4, sgnWait_wrong1 to 4." ++ utFrame ++ whFrame ++ sgnFrame ++ sgnTried },
  { id := "signal-sets", pyFile := "Lib/signal.py", pyFns := ["pthread_sigmask", "sigpending", "valid_signals"]
    statement := "The answer is a new set of _int_to_enum(x, Signals) for each x of r, one after the other, where r is _signal.pthread_sigmask(how, mask) for pthread_sigmask(how, mask), _signal.sigpending() for sigpending() and _signal.valid_signals() for valid_signals(). What is equal to a member is not put into the set again. An r that is no iterable is a TypeError \"'K' object is not iterable\". An exception of one member goes on, and no later one is asked; a StopIteration of Signals(x) is a RuntimeError \"generator raised StopIteration\" in pthread_sigmask(), which uses a generator, and goes on as it is in the other two."
    source := "Lib/signal.py:70-78 and 90-91", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.SignalSets, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.signalSets
    notes := "Sgn/Model.lean. Wrong functions refuted (Sgn/WrongSgn2.lean): sgnMask_wrong1 to 5, sgnPending_wrong1 to 4, sgnValid_wrong1 to 4." ++ utFrame ++ whFrame ++ sgnFrame ++ sgnTried }
]
end PyLean.TextLibs
