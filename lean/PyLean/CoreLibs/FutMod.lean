import PyLean.CoreLibs.FutMod.BaseEntries
import PyLean.CoreLibs.FutMod.PoolEntries

/-! Lib/concurrent/futures/_base.py and thread.py, CPython 3.15.2 -/

namespace PyLean.CoreLibs.FutMod

open PyLean.Registry

def entries : List Entry := baseEntries ++ poolEntries
end PyLean.CoreLibs.FutMod
