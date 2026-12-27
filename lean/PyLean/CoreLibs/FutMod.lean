import PyLean.CoreLibs.FutMod.BaseEntries
import PyLean.CoreLibs.FutMod.PoolEntries
import PyLean.CoreLibs.FutMod.LawEntries

/-! Lib/concurrent/futures/_base.py and thread.py, CPython 3.15.2 -/

namespace PyLean.CoreLibs.FutMod

open PyLean.Registry

def entries : List Entry := baseEntries ++ poolEntries ++ lawEntries
end PyLean.CoreLibs.FutMod
