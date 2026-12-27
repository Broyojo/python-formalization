import PyLean.CoreLibs.SubprocMod.Base

/-! Lib/selectors.py, CPython 3.15.2, uses the words of SubprocMod/Base.lean: steps, loops, `try`. A name of a function or class of the module that is called is a step with that name; what another selector class or the base class does in `super().register(...)` is a step too. The laws in this directory run the mirrored bodies in the place of these steps. -/

namespace PyLean.CoreLibs.SelectMod
export PyLean.CoreLibs.SubprocMod (leaving withE WithE onOr dctS kwHas kwGet kwSet six leaving_is withE_is tries_onOr)
end PyLean.CoreLibs.SelectMod
