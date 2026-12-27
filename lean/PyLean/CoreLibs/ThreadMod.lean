import PyLean.CoreLibs.ThreadMod.Entries
import PyLean.CoreLibs.ThreadMod.LawEntries

/-! Lib/threading.py, CPython 3.15.2 -/

namespace PyLean.CoreLibs.ThreadMod

open PyLean.Registry

def entries : List Entry := stepEntries ++ lawEntries
end PyLean.CoreLibs.ThreadMod
