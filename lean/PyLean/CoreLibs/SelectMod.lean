import PyLean.CoreLibs.SelectMod.Entries
import PyLean.CoreLibs.SelectMod.LawEntries

/-! Lib/selectors.py, CPython 3.15.2 -/

namespace PyLean.CoreLibs.SelectMod

open PyLean.Registry

def entries : List Entry := stepEntries ++ lawEntries
end PyLean.CoreLibs.SelectMod
