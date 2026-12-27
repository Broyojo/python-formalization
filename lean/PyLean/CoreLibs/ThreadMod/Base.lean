import PyLean.CoreLibs.SubprocMod.Base

/-! Lib/threading.py, CPython 3.15.2, uses the words of SubprocMod/Base.lean: steps, loops, `try`, `with`. A lock, a thread and the clock are outsides here: each call of them is a step, whose answer or exception is any. A function that a body makes is `W.clo` with its name and what it takes from the body. A name of the module that is set again after the import is a step each time that it is read; `_active`, `_limbo`, `_dangling` and `_threading_atexits` stay the same objects. -/

namespace PyLean.CoreLibs.ThreadMod
export PyLean.CoreLibs.SubprocMod (leaving withE WithE onOr dctS kwHas kwGet kwSet six leaving_is withE_is tries_onOr)
end PyLean.CoreLibs.ThreadMod
