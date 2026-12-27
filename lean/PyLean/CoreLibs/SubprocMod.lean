import PyLean.CoreLibs.SubprocMod.Entries
import PyLean.CoreLibs.SubprocMod.LawEntries

/-! Lib/subprocess.py on POSIX, CPython 3.15.2 -/

namespace PyLean.CoreLibs.SubprocMod

open PyLean.Registry

def entries : List Entry := stepEntries ++ lawEntries
end PyLean.CoreLibs.SubprocMod
