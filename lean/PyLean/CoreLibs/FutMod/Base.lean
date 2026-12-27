import PyLean.CoreLibs.ThreadMod.Base

/-! Lib/concurrent/futures/_base.py and thread.py, CPython 3.15.2, use the words of SubprocMod/Base.lean: steps, loops, `try`, `with`. A lock, a thread, a queue and the clock are outsides here: each call of them is a step, whose answer or exception is any. A comprehension is a loop that collects a list, which is then given to `set`, `sum` or `deque`. `yield` is a step, at which the caller can throw an exception in. A function that a body makes is `W.clo` with its name and what it takes from the body. A `with` or `try` that a `return` or `break` leaves gives a Bool that says so. -/

namespace PyLean.CoreLibs.FutMod
export PyLean.CoreLibs.SubprocMod (leaving withE WithE onOr leaving_is withE_is tries_onOr)
end PyLean.CoreLibs.FutMod
